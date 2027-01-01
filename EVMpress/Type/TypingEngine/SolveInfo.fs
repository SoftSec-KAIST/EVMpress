module Engine.SolveInfo

open B2R2.BinIR.SSA
open TypeRecTypes
open Helper
open B2R2.BinIR
open B2R2
open System.Collections.Generic
open B2R2.Collections
open EVMpress.Type
open Engine.Expressions
open Engine.Numeric
open EVMpress.Utils

let mkTagVarPub pubAddr var = TagVarPublic (pubAddr, var)

type SolveInfo (perVarTags: Dictionary<TagVar, HashSet<Tag>>,
                varDisjointSet: DisjointSet<TagVar>,
                pubFuncInfos: Dictionary<Addr, PerFuncDataFlowInfo>) =

  let varQueue = UniqueQueue<TagVar>()

  let depRegSet = HashSet<(TagVar * TagVar)>()
  let perVarAffectedVars = Dictionary<TagVar, HashSet<TagVar>>()
  let perVarTempTags = Dictionary<TagVar, HashSet<Tag>>()

  let perVarUntouchedTags = Dictionary<TagVar, HashSet<Tag>>()

  let getSymExpr tagVar =
    fnGetSymExpr pubFuncInfos tagVar

  let rec tryLoadTagVarFromMemoryAtConstant visited mem off =
    let memVar = TagVar.toVar mem
    match perVarTags.TryGetValue mem with
    | _ when (visited: Set<_>).Contains memVar -> None
    | false, _ -> None
    | true, tags ->
      let visited = visited.Add memVar
      tags
      |> Seq.tryPick (function
        | TagRawMemStore (_inMem, addr, value) ->
          match getSymExpr addr
                |> SymExpr.constantFolding
                |> SymExpr.tryToBitVector with
          | None -> None
          | Some addrBv ->
            if not <| BitVector.isEqualTo addrBv off then None
            else Some value
        | _ -> None)
      |> function
        | Some v -> Some v
        | None ->
          let pubAddr = getPubAddrFromTagVar mem
          let pubFuncInfo = pubFuncInfos[pubAddr]
          let memVar = TagVar.toVar mem
          match pubFuncInfo.CPState.SSAEdges.Defs.TryGetValue memVar with
          | false, _ -> None
          | true, stmt ->
            match stmt with
            | Def (_, e) ->
              match e with
              | Var parentMemVar ->
                tryLoadTagVarFromMemoryAtConstant visited (TagVarPublic (pubAddr, parentMemVar)) off
              | _ -> None
            | Phi (_, ids) ->
              ids
              |> Seq.tryPick (fun id ->
                tryLoadTagVarFromMemoryAtConstant visited (TagVarPublic (pubAddr, { memVar with Identifier = id })) off)
            | ExternalCall (_, [ parentMemVar ], _) ->
              tryLoadTagVarFromMemoryAtConstant visited (TagVarPublic (pubAddr, parentMemVar)) off
            | _ -> None

  let expansionCache = Dictionary ()
  let expansionDepthLimit = 10

  let rec expandMemoryReferences tagVar =
    let symExpr = getSymExpr tagVar
    let pubAddr = getPubAddrFromTagVar tagVar
    expandCached pubAddr symExpr 0

  and expandCached pubAddr expr depth =
    let depth = depth + 1
    match SymExpr.tryGetVar expr with
    | None -> expandNode pubAddr expr depth
    | Some var ->
      let symExprKey = (pubAddr, var)
      if depth > expansionDepthLimit then expr
      elif expansionCache.ContainsKey symExprKey then
        expansionCache[symExprKey]
      else
        let newExpr = expandNode pubAddr expr depth
        expansionCache.Add (symExprKey, newExpr)
        newExpr

  and expandNode pubAddr expr depth =
    match expr with
    | SymBinOp (recentVar, BinOpType.APP, SymFuncName "keccak256", args) ->
      let [ inMem; off; len ] = SymExpr.toList args
      let memTagVar = TagVarPublic (pubAddr, Option.get <| SymExpr.tryGetVar inMem)
      let offBv = SymExpr.tryToBitVector off
      let lenBv =
        match SymExpr.constantFolding len with
        | SymNum (_, bv) -> Some bv
        | _ -> None
      match offBv, lenBv with
      | Some offBv, Some lenBv ->
        if not <| offBv.IsZero then expr
        elif BitVector.isEqualTo lenBv 0x20 then
          let firstValue = tryLoadTagVarFromMemoryAtConstant Set.empty memTagVar 0x00
          match firstValue with
          | Some firstValue ->
            let firstValueExpr = expandMemoryReferences firstValue
            let newArgs = SymExpr.ofList [ firstValueExpr ]
            SymBinOp (recentVar, BinOpType.APP, SymFuncName "sha3", newArgs)
          | _ -> expr
        elif BitVector.isEqualTo lenBv 0x40 then
          let firstValue = tryLoadTagVarFromMemoryAtConstant Set.empty memTagVar 0x00
          let secondValue = tryLoadTagVarFromMemoryAtConstant Set.empty memTagVar 0x20
          match firstValue, secondValue with
          | Some firstValue, Some secondValue ->
            let firstValueExpr = expandMemoryReferences firstValue
            let secondValueExpr = expandMemoryReferences secondValue
            let newArgs = SymExpr.ofList [ firstValueExpr; secondValueExpr ]
            SymBinOp (recentVar, BinOpType.APP, SymFuncName "sha3", newArgs)
          | _ ->
#if TYPEDEBUG
            printfn "[-] cannot resolve into sha3: %A, %A" firstValue secondValue
#endif
            expr
        else expr
      | _ -> expr
    | SymBinOp (recentVar, binOpType, symOperand1, symOperand2) ->
      let expandedOperand1 = expandCached pubAddr symOperand1 depth
      let expandedOperand2 = expandCached pubAddr symOperand2 depth
      SymBinOp (recentVar, binOpType, expandedOperand1, expandedOperand2)
    | SymCast (recentVar, castKind, symOperand) ->
      let expandedOperand = expandCached pubAddr symOperand depth
      SymCast (recentVar, castKind, expandedOperand)
    | SymUnOp (recentVar, unOpType, symOperand) ->
      let expandedOperand = expandCached pubAddr symOperand depth
      SymUnOp (recentVar, unOpType, expandedOperand)
    | SymRelOp (recentVar, relOpType, symOperand1, symOperand2) ->
      let expandedOperand1 = expandCached pubAddr symOperand1 depth
      let expandedOperand2 = expandCached pubAddr symOperand2 depth
      SymRelOp (recentVar, relOpType, expandedOperand1, expandedOperand2)
    | SymLoad (recentVar, memVar, addr) ->
      let newAddr = expandCached pubAddr addr depth
      SymLoad (recentVar, memVar, newAddr)
    | SymStore (recentVar, memVar, addr, value) ->
      let newAddr = expandCached pubAddr addr depth
      let newValue = expandCached pubAddr value depth
      SymStore (recentVar, memVar, newAddr, newValue)
    | SymExtract (recentVar, symOperand) ->
      let expandedOperand = expandCached pubAddr symOperand depth
      SymExtract (recentVar, expandedOperand)
    | SymIte (recentVar, symOperand1, symOperand2, symOperand3) ->
      let expandedOperand1 = expandCached pubAddr symOperand1 depth
      let expandedOperand2 = expandCached pubAddr symOperand2 depth
      let expandedOperand3 = expandCached pubAddr symOperand3 depth
      SymIte (recentVar, expandedOperand1, expandedOperand2, expandedOperand3)
    | _ -> expr

  let fnRegisterDep srcVar dstVar =
    let regKey = (srcVar, dstVar)
    if not <| depRegSet.Add regKey then ()
    else
      if perVarAffectedVars.ContainsKey dstVar then
        let vars = perVarAffectedVars[dstVar]
        (vars: HashSet<_>).Add srcVar |> ignore
      else
        let vars = HashSet ()
        perVarAffectedVars.Add (dstVar, vars)
        perVarAffectedVars[dstVar] <- vars

  let pushUntouchedTag var tag =
    if perVarUntouchedTags.ContainsKey var then
      let tags = perVarUntouchedTags[var]
      (tags: HashSet<_>).Add tag |> ignore
    else
      let tags = HashSet ()
      tags.Add tag |> ignore
      perVarUntouchedTags[var] <- tags

  let fnRegisterTag var tag =
    match perVarTags.TryGetValue var with
    | true, tags when tags.Contains tag -> false
    | _ ->
      if perVarTempTags.ContainsKey var then
        let tags = perVarTempTags[var]
        (tags: HashSet<_>).Add tag |> ignore
      else
        let tags = HashSet ()
        tags.Add tag |> ignore
        perVarTempTags[var] <- tags
      pushUntouchedTag var tag
      true

  let fnPushVarToWorklist var =
    varQueue.Enqueue var
    match perVarAffectedVars.TryGetValue var with
    | false, _ -> ()
    | true, vars ->
      for affectedVar in vars do
        varQueue.Enqueue affectedVar

  let fnParseTagToAddDeps srcVar tag =
    let dstVars = Tag.getTagVars tag
    for dstVar in dstVars do fnRegisterDep srcVar dstVar

  let rec convertToStorageSymLoc addr e =
    match e with
    | SymNum (_, bv) -> SymLoc.Const bv
    | SymBinOp (_, _, SymFuncName "sload", args) ->
      let [ loc ]= SymExpr.toList args
      SymLoc.SLoad <| convertToStorageSymLoc addr loc
    | SymBinOp (_, _, SymFuncName "sha3", args) ->
      let args = SymExpr.toList args
      match args with
      | [ loc ] -> SymLoc.Hash [ convertToStorageSymLoc addr loc ]
      | [ _; loc ] -> SymLoc.Hash [ SymLoc.PlaceHolder; convertToStorageSymLoc addr loc ]
    | SymBinOp (_, BinOpType.ADD, e1, e2) ->
      convertToStorageSymLoc addr e1 + convertToStorageSymLoc addr e2
    | SymVar var ->
      let funcInfo = fnGetFuncInfo pubFuncInfos addr
      match fnTryGetPhiLoopInfo funcInfo var with
      | None -> SymLoc.PlaceHolder
      | Some phiLoopInfo ->
        let i = phiLoopInfo.Initial
        let i = TagVarPublic (addr, i) |> expandMemoryReferences
        let d = phiLoopInfo.Delta
        let d = TagVarPublic (addr, d) |> expandMemoryReferences
        match i, d with
        | someInitValue, SymNum (_, bv) when bv.IsOne ->
          convertToStorageSymLoc addr someInitValue + SymLoc.PlaceHolder
        | _ -> SymLoc.PlaceHolder
    | _ -> SymLoc.PlaceHolder

  member __.PerVarTags with get()= perVarTags

  member __.PubFuncInfos with get()= pubFuncInfos

  member __.Worklist with get()= varQueue

  member __.PerVarTempTags with get()= perVarTempTags

  member __.GetTagsFromTagVar tagVar =
    match perVarTags.TryGetValue tagVar with
    | false, _ -> seq{}
    | true, tags -> tags

  member __.AddNewTagVar tagVar =
    if __.PerVarTags.ContainsKey tagVar then ()
    else __.PerVarTags.Add (tagVar, HashSet ())

  member __.AddTagBase currVar tagVar tag addDeps =
    let isCurrentlyHandled = tagVar = currVar
    if isCurrentlyHandled then
      if fnRegisterTag tagVar tag then
        if addDeps then fnParseTagToAddDeps tagVar tag
        fnPushVarToWorklist tagVar
    else
      let okay =
        match perVarTags.TryGetValue tagVar with
        | false, _ ->
          let tags = HashSet ()
          tags.Add tag |> ignore
          perVarTags[tagVar] <- tags
          true
        | true, tags when tags.Contains tag ->
          false
        | true, tags ->
          tags.Add tag |> ignore
          true
      if okay then
        if addDeps then fnParseTagToAddDeps tagVar tag
        fnPushVarToWorklist tagVar

  member __.AddTag currVar tagVar tag =
    __.AddTagBase currVar tagVar tag true

  member __.AddEquality currVar var1 var2 =
    __.AddTagBase currVar var1 (TagEqualsTo var2) false
    __.AddTagBase currVar var2 (TagEqualsTo var1) false

  member __.PopUntouchedTags tagVar =
    match perVarUntouchedTags.TryGetValue tagVar with
    | false, _ -> []
    | true, tags ->
      let ret = tags |> Seq.toList
      tags.Clear ()
      ret

  member __.GetSymExpr tagVar =
    getSymExpr tagVar

  member __.TryLoadTagVarFromMemoryAtConstant mem off =
    tryLoadTagVarFromMemoryAtConstant Set.empty mem off

  member __.ExpandSymExpr tagVar =
    expandMemoryReferences tagVar

  member __.GetCPStateFromTagVar tagVar =
    fnGetCPStateFromTagVar pubFuncInfos tagVar

  member __.GetFuncInfoFromTagVar tagVar =
    fnGetPubAddrFromTagVar tagVar
    |> fnGetFuncInfo pubFuncInfos

  member __.ConvertToStorageSymLoc addr e =
    convertToStorageSymLoc addr e

  member __.InitWorklist () =
    for tagVar in perVarTags.Keys do
      varQueue.Enqueue tagVar
      match perVarTags.TryGetValue tagVar with
      | false, _ -> ()
      | true, tags ->
        for tag in tags do
          pushUntouchedTag tagVar tag

let tryGetRootMemVarFromFreePtrTagVar (solveInfo: SolveInfo) tv =
  let funcInfo = solveInfo.GetFuncInfoFromTagVar tv
  let pubAddr = getPubAddrFromTagVar tv
  let m = solveInfo.PubFuncInfos[pubAddr].RootMemMemo
  fnTryGetRootMemVarFromFreePtrVar m funcInfo (TagVar.toVar tv)

let getPossibleSymExprsFromPhiSymVar (solveInfo: SolveInfo) pubAddr kv =
  let v = SymExpr.toVar kv
  let tagVar = TagVarPublic (pubAddr, v)
  let cpState = solveInfo.GetFuncInfoFromTagVar tagVar
  let ids = fnGetPhiIds cpState v
  fnExpandPhiVarsToSymExprs cpState v ids
