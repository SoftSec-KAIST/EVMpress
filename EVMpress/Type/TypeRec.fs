module TypeRec

open B2R2
open B2R2.BinIR
open B2R2.BinIR.SSA
open B2R2.MiddleEnd.ControlFlowGraph
open B2R2.MiddleEnd.BinGraph
open System.Collections.Generic
open TypeRecTypes
open System.Threading.Tasks

open Prelude
open Prelude.Global
open Engine
open B2R2.MiddleEnd.DataFlow
open B2R2.MiddleEnd.ControlFlowAnalysis
open B2R2.MiddleEnd.ControlFlowAnalysis.Strategies
open SolveInfo
open B2R2.Collections
open B2R2.MiddleEnd
open EVMpress.Type
open Engine.Expressions
open Engine.Numeric
open EVMpress.Utils

let filterAddr = None

[<AutoOpen>]
module private HelperFunctions =
  let rec unrollAppArgs (args: BinIR.SSA.Expr) =
    match args with
    | SSA.ExprList args -> args
    | _ -> failwith "invalid app arg format"

  let isBVEqualTo bv (n: bigint) =
    (bv: BitVector).BigValue = n

  let fnGetCPState m addr =
    let { CPState = cpState } = (m: Dictionary<_, _>)[addr]
    cpState

  let fnGetCPStateFromTagVar m tagVar =
     match tagVar with
     | TagVarPublic (pubAddr, _) -> fnGetCPState m pubAddr
     | _ -> failwith "cannot get CPState from non-public tag var"

  let fnGetPubAddrFromTagVar tagVar =
    match tagVar with
    | TagVarPublic (pubAddr, _) -> pubAddr
    | _ -> failwith "cannot get pub addr from non-public tag var"

  let fnGetPhiIds (cpState: SSASparseDataFlow.State<_>) var =
    match cpState.SSAEdges.Defs.TryGetValue var with
    | false, _ -> []
    | true, stmt ->
      match stmt with
      | Phi (_, ids) -> List.ofArray ids
      | _ -> []

  let fnIsSymExprFreePtr addrExpr =
    match addrExpr with
    | SymBinOp (_, BinOpType.APP, SymFuncName "mload", args) ->
      let args = SymExpr.toList args
      let [ inMemExpr; addrExpr ] = args
      match addrExpr with
      | SymNum (_, bv) when isBVEqualTo bv 0x40UL -> true
      | _ -> false
    | _ -> false
  let rec fnTryFindDominatingFreeMemVarAux bundle s memVar =

    let key = (memVar: SSA.Variable).Identifier
    let m = (bundle: PerFuncDataFlowInfo).RootMemMemo
    let cpState = bundle.CPState
    match (m: Dictionary<_, _>).TryGetValue key with
    | true, v when v <> None -> v
    | _ ->
      let retVal =
        if Set.contains memVar.Identifier s then None
        else
          let s = Set.add memVar.Identifier s
          match (cpState: FakeCPState).SSAEdges.Defs.TryGetValue memVar with
          | false, _ -> Some { Kind = MemVar; Identifier = 0 }
          | true, stmt->
            match stmt with
            | Phi (_, ids) ->
              let followedMemVars =
                ids
                |> Seq.map (fun id -> fnTryFindDominatingFreeMemVarAux bundle s { memVar with Identifier = id })
                |> Seq.choose id
                |> Seq.distinct

              if Seq.length followedMemVars > 1 then
                Seq.tryHead followedMemVars
              else
                if Seq.isEmpty followedMemVars then
                  Some { Kind = MemVar; Identifier = 0 }
                else
                  Seq.tryExactlyOne followedMemVars
            | Def (_, e) ->
              match e with
              | _ -> failwith "TODO: invalid mem def expr"
            | ExternalCall (e, inVars, _) ->
              let [ inMemVar ] = inVars
              match e with
              | BinOp (BinOpType.APP, _, FuncName "mstore", args) ->
                let args = unrollAppArgs args
                let [ addr; value ] = args
                let symAddr = SymExpr.ofExpr bundle addr
                match symAddr with
                | SymNum (_, bv) when isBVEqualTo bv 0x40UL -> Some memVar
                | _ -> fnTryFindDominatingFreeMemVarAux bundle s inMemVar
              | _ -> fnTryFindDominatingFreeMemVarAux bundle s inMemVar
            | _ -> failwithf "TODO: invalid mem store stmt: %A" stmt
      m[key] <- retVal
      retVal
  let fnTryGetRootMemVarFromFreePtrVar bundle loc =
    match SymExpr.ofExpr bundle (Var loc) with
    | e when fnIsSymExprFreePtr e ->
      match e with
      | SymBinOp (_, BinOpType.APP, SymFuncName "mload", args) ->
        let args = SymExpr.toList args
        let [ SymVar inMem; _kLoc ] = args
        fnTryFindDominatingFreeMemVarAux bundle Set.empty inMem
      | _ -> failwith "this must be an mload expression"
    | _ -> None

let DefaultRules = ""

type TypeRecoverer (brew: BinaryBrew<EVMFuncUserContext, DummyContext>,
                    pubBodyAddresses: Addr list) =
  let hdl = brew.BinHandle
  let dataFlowManager = DataFlowManager(hdl)
  let superCFGManager = SuperCFGManager(brew, dataFlowManager, pubBodyAddresses)
  let mutable gapAsRoots = false

  let getOffsetFromBigIntBitmask bi =
    let rec fn bi off =
      if (bigint.Remainder (bi, 256)) <> 0 then off
      else
        let bi = bi >>> 8
        fn bi (off + 1)
    fn bi 0

  let refinePrivateArray (solveInfo: SolveInfo) typeOf elementsOf privateVar ty =
    match ty with
    | TyArray (TyTop, length) when length > 0 ->
      let elementsAtCall = function
        | TagSupertypeOf (TagVarPublic _ as v) when typeOf v = ty -> elementsOf v
        | _ -> Seq.empty
      let candidate =
        solveInfo.GetTagsFromTagVar privateVar
        |> Seq.collect elementsAtCall
        |> Seq.map typeOf
        |> Seq.filter ((<>) TyTop)
        |> Seq.distinct
        |> Seq.tryExactlyOne
      match candidate with
      | Some ((TyUInt _ | TyInt _ | TyBytesN _ | TyAddr | TyBool) as elem) ->
        TyArray (elem, length)
      | _ -> ty
    | _ -> ty

  let inferTypes (solveInfo: SolveInfo)
                  privArgRetInfos
                  finalFuncTypes =
    let calldataRegions = Dictionary ()
    let returnMemoryRegions = Dictionary ()
    let storageRegions = Dictionary ()
    let fnFindRootVarFromTagVar tv =
      match tv with
      | TagVarPublic (pubAddr, v) ->
        let cpState = solveInfo.PubFuncInfos[pubAddr].CPState
        let foundRootVar = findRootVar cpState v
        TagVarPublic (pubAddr, foundRootVar)
      | _ -> tv

#if !TYPEDEBUG
    let typeMemo = Dictionary ()
#else
    let typeMemo = Vis.perTagVarTypes
#endif
    let containsUsedAsArithOperand tags skipDiv =
      tags |> Seq.exists (fun t ->
        match t with
        | TagUsedInArithOp (BinOpType.DIV, 1) when skipDiv -> false
        | TagUsedInArithOp _ -> true
        | _ -> false)
    let containsUsedAsRelOperand tags =
      tags |> Seq.exists (fun t ->
        match t with
        | TagUsedAsRelOperand _ -> true
        | _ -> false)
    let containsUsedAsHighLevJumpCond tags =
      tags |> Seq.exists (fun t ->
        match t with
        | TagUsedAsHighLevJumpCond  -> true
        | _ -> false)
    let containsIsFreeMemPtr tags =
      tags |> Seq.exists (fun t ->
        match t with
        | TagIsFreeMemPtr -> true
        | _ -> false)
    let rec fnGetTypeFromTags tags =
      fnGetTypeFromTagsAux ImmDict.Empty tags

    and fnGetTypeFromTagsAux visited tags =
      let mutable ty = TyTop
      for (tag: Tag) in tags do
        match tag with
        | TagIsSigned -> ty <- Type.meet ty <| TyInt 256
        | TagSubtypeOf v -> ty <- Type.meet ty <| fnGetTypeFromTagVarAux visited v
        | TagAddress -> ty <- Type.meet ty <| TyAddr
        | TagAndWithBitmask bv when BitVector.isBitmask bv && BitVector.getBitmaskBits bv % 8 = 0 ->
          ty <- Type.meet ty <| TyUInt (BitVector.getBitmaskBits bv)
        | TagArray (v, len) ->
          ty <- Type.meet ty <| TyArray (fnGetTypeFromTagVarAux visited v, len)
        | TagDoubleIsZero
          when not <| containsUsedAsArithOperand tags true
            && not <| containsUsedAsRelOperand tags ->
          ty <- Type.meet ty <| TyBool
        | TagStoredAsString -> ty <- Type.meet ty <| TyBytes
        | TagHash _ -> ty <- Type.meet ty (TyBytesN 32)
        | TagHasType t -> ty <- Type.meet ty t
        | _ -> ()
      let ty = fnPostprocessType ty tags
      ty
    and fnPostprocessType ty tags =
      if ty = TyTop && containsIsFreeMemPtr tags then TyBytes
      else if containsUsedAsArithOperand tags true || containsUsedAsRelOperand tags then ty
      else
        match ty with
        | TyUInt 160 -> TyAddr
        | TyUInt 8 when containsUsedAsHighLevJumpCond tags -> TyBool
        | _ -> ty
    and fnGetTypeFromTagVar var =
      let rootVar = fnFindRootVarFromTagVar var
      fnGetTypeFromTagVarAux ImmDict.Empty rootVar
    and fnGetTypeFromTagVarAux (visited: ImmDict<_, _>) var =
      if typeMemo.ContainsKey var then typeMemo[var]
      else
        let visited = visited.Add (var, TyTop)
        typeMemo[var] <- TyTop
#if TYPEDEBUG
        match var with
        | TagVarPublic (pubAddr, v) ->
          ()
        | _ -> ()
#endif
        let var = fnFindRootVarFromTagVar var
        match solveInfo.PerVarTags.TryGetValue var with
        | false, _ -> TyTop
        | true, tags ->
          let ty = fnGetTypeFromTagsAux visited tags
          typeMemo[var] <- ty
          ty

    let fnGetCPStateFromTagVar tv =
      fnGetCPStateFromTagVar solveInfo.PubFuncInfos tv

    let fnTryGetRootMemVarFromFreePtrTagVar tv =
      let pubAddr = fnGetPubAddrFromTagVar tv
      let bundle = solveInfo.PubFuncInfos[pubAddr]
      fnTryGetRootMemVarFromFreePtrVar bundle (TagVar.toVar tv)
    let fnGetCalldataRegion pubAddr =
      match calldataRegions.TryGetValue pubAddr with
      | false, _ ->
        let m = Dictionary ()
        calldataRegions[pubAddr] <- m
        m
      | true, m -> m
    let fnGetCalldataReturnRegion pubAddr =
      match returnMemoryRegions.TryGetValue pubAddr with
      | false, _ ->
        let m = Dictionary ()
        returnMemoryRegions[pubAddr] <- m
        m
      | true, m -> m
    let perPrivFunc = Dictionary ()
    let findKeyTagVar tags =
      tags
      |> Seq.pick (fun tag ->
        match tag with
        | TagHasKey v -> Some v
        | _ -> None)
    let tryFindKeyTagVarFromTagVar tv =
      match solveInfo.PerVarTags.TryGetValue tv with
      | false, _ ->
        None
      | true, tags -> Some <| findKeyTagVar tags
    let symHandledSet = HashSet ()
    let updateStorageRegion slot (mask: BitVector) ty =
      let off =
        if mask.IsZero then 0UL
        else getOffsetFromBigIntBitmask mask.BigValue |> uint64
      let k = slot, off
      match storageRegions.TryGetValue k with
      | true, _ when ty = TyTop || ty = TyUInt 256 -> ()
      | _ ->
        let prev = storageRegions.TryGetValue k |> function true, t -> t | _ -> TyTop
        let next = Type.meet prev ty
        let rec fnPostProcess ty =
          match ty with
          | TyUInt 7 -> TyBytes
          | TyMapping (k, v) ->
            let k = fnPostProcess k
            let v = fnPostProcess v
            TyMapping (k, v)
          | TyArray (v, len) ->
            let v = fnPostProcess v
            TyArray (v, len)
          | TyStruct m when m.Count = 1 ->
            let valTy = m.Values |> Seq.exactlyOne
            let valTy = fnPostProcess valTy
            valTy
          | _ -> ty
        let next = fnPostProcess next
        storageRegions[k] <- next
#if TYPEDEBUG
        printfn "[+] updated into: %A" <| storageRegions[k].ToString ()
#endif
    let rec getTypeFromCallSymLoc symLoc =
      match symLoc with
      | SymLoc.BinOp (BinOpType.ADD, symLocAdjust, SymLoc.CLoad (pubAddr, p)) ->
        let ty = fnGetTypeFromTagVar (TagVarSym symLoc)
        match ty with
        | TyArray (elemTy, 0) ->
          let symLocElem = SymLoc.CLoad (pubAddr, symLoc + SymLoc.Const (BitVector(0x20, 256<rt>)))
          let elemTy' = fnGetTypeFromTagVar (TagVarSym symLocElem)
          let elemTyMerged =
            if elemTy' = TyTop then elemTy
            else elemTy'
          TyArray (elemTyMerged, 0)
        | TyArray (elemTy, len) ->
          let symLocElem = SymLoc.CLoad (pubAddr, symLoc)
          let elemTy' = fnGetTypeFromTagVar (TagVarSym symLocElem)
          TyArray (elemTy', len)
        | TyBytes ->
          let start = symLoc + SymLoc.Const (BitVector(0x20, 256<rt>))
          match fnGetTypeFromTagVar (TagVarSym (SymLoc.CLoad (pubAddr, start))) with
          | TyTop | TyBot -> TyString
          | _ -> TyBytes
        | _ -> TyBot
      | SymLoc.CLoad (pubAddr, SymLoc.Const bv_loc) ->
        let symLocAdjust = SymLoc.Const (BitVector(0x4, 256<rt>))
        let symLocPtr = symLocAdjust + symLoc
        match getTypeFromCallSymLoc symLocPtr with
        | TyBot -> fnGetTypeFromTagVar <| TagVarSym symLoc
        | ty -> ty
      | _ -> TyBot
    let handleSymbolicVarCalldata (var: TagVar) tags =
      let zeroBv = BitVector(0L, rt)
      match var with
      | TagVarSym symLoc ->
        match symLoc with
        | SymLoc.CLoad (pubAddr, SymLoc.Const bv_loc) ->
          let tagVarVal = symLoc
          let ty = getTypeFromCallSymLoc tagVarVal
          let region = fnGetCalldataRegion pubAddr
          let locBigint = bv_loc.BigValue
          region[locBigint] <- ty
        | _ -> ()
      | _ -> ()
    let mergeArrayElement baseTy elemTy =
      match baseTy with
      | TyArray (prevElemTy, len) -> TyArray (Type.meet prevElemTy elemTy, len)
      | TyBytes -> TyBytes
      | _ -> TyArray (elemTy, 0)

    let handleSymbolicVarStorage (var: TagVar) tags =
      if not var.IsTagVarSym then ()
      else
#if TYPEDEBUG
        printfn "Symbolic var: %A -> %A" var ((fnGetTypeFromTags tags).ToString ())
#endif
        let zeroBv = BitVector(0L, rt)
        let hasNumericUse () =
          tags |> Seq.exists (function
            | TagUsedInArithOp ((BinOpType.SHR | BinOpType.SHL | BinOpType.DIV), (0 | 1)) -> false
            | TagUsedInArithOp _ | TagUsedAsRelOperand _ -> true
            | _ -> false)
        match var with
        | TagVarSym (SymLoc.BinOp (
            BinOpType.AND,
            SymLoc.SLoad (SymLoc.BinOp (BinOpType.ADD, (SymLoc.Hash [ _; SymLoc.Const bv_loc ] as mapSymLoc), SymLoc.Const bv_structFieldOff)),
            SymLoc.Const bv_posMask)) ->
          let mapTagVar = TagVarSym mapSymLoc
          let keyTagVar = tryFindKeyTagVarFromTagVar mapTagVar
          let keyTy =
            match keyTagVar with
            | Some keyTagVar -> fnGetTypeFromTagVar keyTagVar
            | None -> TyTop
          let fieldOffInt = BitVector.ToInt32 bv_structFieldOff
          let posMaskInt = BitVector.getMSBOffset bv_posMask
          let valueTy = fnGetTypeFromTags tags
          let ty = TyStruct <| Map [ fieldOffInt, TyStruct <| Map [ posMaskInt, valueTy ] ]
          let finalTy = TyMapping (keyTy, ty)
          updateStorageRegion bv_loc zeroBv finalTy
        | TagVarSym symLoc ->
          match symLoc with
          | _ when symHandledSet.Contains var -> ()
          | SymLoc.SLoad (SymLoc.BinOp (BinOpType.ADD, SymLoc.Hash [ SymLoc.Const slotBv ], SymLoc.PlaceHolder) as baseLoc) ->
            let baseTy = fnGetTypeFromTagVar (TagVarSym baseLoc)
            let elemTy = fnGetTypeFromTags tags
            let ty = mergeArrayElement baseTy elemTy

            updateStorageRegion slotBv zeroBv ty
          | SymLoc.BinOp (
              BinOpType.AND,
              SymLoc.SLoad (
                SymLoc.BinOp (
                  BinOpType.ADD,
                  SymLoc.Hash [ SymLoc.Const slotBv ],
                  SymLoc.PlaceHolder) as baseLoc
                ),
              SymLoc.Const maskBv)
            ->
            let baseTy = fnGetTypeFromTagVar (TagVarSym baseLoc)
            let elemTy = fnGetTypeFromTags tags
            let off = getOffsetFromBigIntBitmask maskBv.BigValue
            let elemTy = TyStruct <| Map.empty.Add (off, elemTy)
            let ty = mergeArrayElement baseTy elemTy

            updateStorageRegion slotBv zeroBv ty
          | SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const slotBv), SymLoc.Const maskBv) ->
            let ty = fnGetTypeFromTags tags
            let ty =
              if ty = TyUInt 8 && not maskBv.IsZero
                 && getOffsetFromBigIntBitmask maskBv.BigValue > 0
                 && not (hasNumericUse ()) then TyBool
              else ty
            updateStorageRegion slotBv maskBv ty
          | SymLoc.SLoad (SymLoc.BinOp (BinOpType.ADD, innerLoc, SymLoc.Const bv_fieldOffset)) ->
            let fieldOffset = bv_fieldOffset |> BitVector.ToInt32
            let tyValue = fnGetTypeFromTags tags
            let tyStruct = TyStruct <| Map.ofList [ (fieldOffset, tyValue) ]
            match innerLoc with
            | SymLoc.Hash [ _; SymLoc.Const slotBv ] ->
              let tagVarInnerLoc = TagVarSym <| SymLoc.SLoad innerLoc
              let keyTagVar = tryFindKeyTagVarFromTagVar tagVarInnerLoc
              let keyTy =
                match keyTagVar with
                | Some keyTagVar ->
                  fnGetTypeFromTagVar keyTagVar
                | _ -> TyTop
              let ty = TyMapping (keyTy, tyStruct)
              updateStorageRegion slotBv zeroBv ty
            | _ -> ()
          | SymLoc.SLoad (SymLoc.Hash [ _; SymLoc.Hash [ _; SymLoc.Const slotBv ] as innerSymLoc ] as outerSymLoc) ->
            let innerTagVarSym = TagVarSym innerSymLoc
            let innerTags = solveInfo.PerVarTags[innerTagVarSym]
            let innerKeyTy = fnGetTypeFromTagVar <| findKeyTagVar innerTags
            let outerTagVarSym = TagVarSym outerSymLoc
            let outerTags = solveInfo.PerVarTags[outerTagVarSym]
            let keyTy = fnGetTypeFromTagVar <| findKeyTagVar outerTags
            let valueTagVar = var
            let valueTy = fnGetTypeFromTagVar valueTagVar
            updateStorageRegion slotBv zeroBv <| TyMapping (innerKeyTy, TyMapping (keyTy, valueTy))
          | SymLoc.BinOp (
              BinOpType.AND,
              SymLoc.SLoad (SymLoc.Hash [ _; SymLoc.Hash [ _; SymLoc.Const slotBv ] as innerSymLoc ] as outerSymLoc),
              SymLoc.Const bvMask
            ) ->
            let innerTagVarSym = TagVarSym innerSymLoc
            let innerTags = solveInfo.PerVarTags[innerTagVarSym]
            let innerKeyTy = fnGetTypeFromTagVar <| findKeyTagVar innerTags
            let outerTagVarSym = TagVarSym outerSymLoc
            let outerTags = solveInfo.PerVarTags[outerTagVarSym]
            let keyTy = fnGetTypeFromTagVar <| findKeyTagVar outerTags
            let valueTagVar = var
            let valueTy = fnGetTypeFromTagVar valueTagVar
            updateStorageRegion slotBv zeroBv <| TyMapping (innerKeyTy, TyMapping (keyTy, valueTy))
          | SymLoc.SLoad (SymLoc.Hash [ _; SymLoc.Const slotBv ]) ->
            let keyTagVar = findKeyTagVar tags
            let valueTagVar = var
            let keyTy = fnGetTypeFromTagVar keyTagVar
            let valueTy = fnGetTypeFromTagVar valueTagVar
            let valueTy = TyStruct <| Map.ofList [ (0, valueTy) ]
            updateStorageRegion slotBv zeroBv <| TyMapping (keyTy, valueTy)
          | SymLoc.SLoad (innerLoc) ->
            match innerLoc with
            | SymLoc.Const slotBv ->
              let ty = fnGetTypeFromTags tags
              let ty = TyStruct <| Map.ofList [ (0, ty) ]
              updateStorageRegion slotBv zeroBv ty
            | _ -> ()
          | SymLoc.BinOp (BinOpType.AND, (SymLoc.SLoad (SymLoc.Hash [ _; SymLoc.Const slotBv ]) as parentSymLoc), SymLoc.Const maskBv) ->
            let parentTagVar = TagVarSym parentSymLoc
            let parentTags = solveInfo.PerVarTags[parentTagVar]
            let keyTagVar = findKeyTagVar parentTags
            let valueTagVar = var
            let keyTy = fnGetTypeFromTagVar keyTagVar
            let valueTy = fnGetTypeFromTagVar valueTagVar
            symHandledSet.Add parentTagVar |> ignore
            let off = getOffsetFromBigIntBitmask maskBv.BigValue
            let tyStruct = TyStruct <| Map.empty.Add (off, valueTy)
            let finalTy = TyMapping (keyTy, tyStruct)
            updateStorageRegion slotBv zeroBv <| finalTy
          | _ -> ()
        | _ -> ()
    for (KeyValue (var, tags)) in solveInfo.PerVarTags do
      handleSymbolicVarCalldata var tags
      handleSymbolicVarStorage var tags
      match var with
      | TagVarPrivate (privAddr, nth, isParam) ->
        let mutable ty = TyBot
        for tag in tags do
          match tag with
          | TagSupertypeOf v ->
            let currTy = fnGetTypeFromTagVar v
            ty <- Type.join ty currTy
          | _ -> ()
        if not <| perPrivFunc.ContainsKey privAddr then perPrivFunc[privAddr] <- List ()
        let info = (isParam, nth, ty)
        perPrivFunc[privAddr].Add info
#if TYPEDEBUG
        printfn "priv %x %b: %A -> %A" privAddr isParam nth ty
#endif
      | _ -> ()

      let backwardSliceToGatherFreeMemStoreTags pubAddr currId upperBoundId =
        let workingMemVars = UniqueQueue ()
        let visited = HashSet ()
        let mutable collectedTags = []
        workingMemVars.Enqueue <| { Kind = MemVar; Identifier = currId }
        while not workingMemVars.IsEmpty do
          let currMemVar = workingMemVars.Dequeue ()
          if not <| visited.Add currMemVar then ()
          else
            let currTagVar = TagVarPublic (pubAddr, currMemVar)
            match solveInfo.PerVarTags.TryGetValue currTagVar with
            | false, _ -> ()
            | true, tags ->
              for tag in tags do
                match tag with
                | TagHasFreeMemStore (rootFreeMemVar, _, _)
                  when rootFreeMemVar
                       |> TagVar.toVar
                       |> (fun v -> v.Identifier = upperBoundId) ->
                  collectedTags <- tag::collectedTags
                | _ -> ()
            let cpState = solveInfo.GetCPStateFromTagVar currTagVar
            match cpState.SSAEdges.Defs.TryGetValue currMemVar with
            | false, _ -> ()
            | true, stmt->
              match stmt with
              | ExternalCall (BinOp _, inVars, outVars) ->
                let [inMemVar] = inVars
                workingMemVars.Enqueue inMemVar
              | _ -> ()
        collectedTags |> List.rev

      let isTagVarUsedAsOffset tv =
        match solveInfo.PerVarTags.TryGetValue tv with
        | false, _ -> false
        | true, tags ->
          tags |> Seq.exists (fun t ->
            match t with
            | TagUsedAsMemStoreOffset -> true
            | _ -> false)
      let isSymExprUsedAsOffsetForReturn symExpr =
        match symExpr with
        | SymBinOp (_, BinOpType.SUB, SymBinOp (_, BinOpType.ADD, offsetSymExpr, freePtr1), freePtr2)
          when fnIsSymExprFreePtr freePtr1 && freePtr1 = freePtr2 -> true
        | _ -> false

      for tag in tags do
        match tag with
        | TagReturn (memVar, locVar, lenVar) ->
          let lenSymExpr = solveInfo.ExpandSymExpr lenVar
          let maybeLen =
            match lenSymExpr with
            | SymBinOp (_, BinOpType.ADD, SymNum (_, n), SymBinOp (_, BinOpType.SUB, a, b))
            | SymBinOp (_, BinOpType.ADD, SymBinOp (_, BinOpType.SUB, a, b), SymNum (_, n))
              when SymExpr.isFreePtr a && SymExpr.isFreePtr b && n.BigValue = 32I -> Some n
            | SymNum (_, n) when n.BigValue <= 32768I -> Some n
            | SymBinOp (_, BinOpType.SUB,
                      SymBinOp (_, BinOpType.ADD, freePtr1, SymNum (_, bv_len)),
                      freePtr2)
            | SymBinOp (_, BinOpType.SUB,
                      SymBinOp (_, BinOpType.ADD, SymNum (_, bv_len), freePtr1),
                      freePtr2)
              when SymExpr.isFreePtr freePtr1 && SymExpr.isFreePtr freePtr2
              ->
              Some bv_len
            | _ -> None
          let pubAddr = fnGetPubAddrFromTagVar memVar
          match fnTryGetRootMemVarFromFreePtrTagVar locVar with
          | None -> ()
          | Some rootFreeMemVar ->
            let upperBoundId = rootFreeMemVar.Identifier
            let currID = memVar |> TagVar.toVar |> fun v -> v.Identifier
            let collectedTags = backwardSliceToGatherFreeMemStoreTags pubAddr currID upperBoundId
            let heads = ResizeArray<int * SymExpr> ()
            let mutable singleDynamicHead = false
            for memTag in collectedTags do
              match memTag with
              | TagHasFreeMemStore (_, addrTagVar, valueTagVar) ->
#if TYPEDEBUG
                printfn "mem store addr and value"
                let otherSymExpr = solveInfo.ExpandSymExpr addrTagVar
                printfn "%A" otherSymExpr
                let valueSymExpr = solveInfo.ExpandSymExpr valueTagVar
                printfn "%A" valueSymExpr
                match valueSymExpr with
                | SymBinOp (_, BinOpType.APP, SymFuncName "mload", v) ->
                  let [_;v] = SymExpr.toList v
                  let var = SymExpr.toVar v
                  let cpState = fnGetCPStateFromTagVar addrTagVar
                  let exprs = fnTryGetPhiArgSymExprs cpState v
                  ()
                | _ -> ()
#endif
                let addr = solveInfo.ExpandSymExpr addrTagVar |> SymExpr.normalizeFreeOffset
                let recordHead off =
                  match solveInfo.ExpandSymExpr valueTagVar with
                  | SymBinOp (_, BinOpType.SUB, tail, start) when SymExpr.isFreePtr start ->
                    heads.Add (off, SymExpr.normalizeFreeOffset tail)
                  | _ -> ()
                match addr with
                | p when SymExpr.isFreePtr p -> recordHead 0
                | SymBinOp (_, BinOpType.ADD, p, SymNum (_, n))
                | SymBinOp (_, BinOpType.ADD, SymNum (_, n), p)
                  when SymExpr.isFreePtr p && n.BigValue < 32768I && n.BigValue % 32I = 0I ->
                  recordHead (BitVector.ToInt32 n)
                | _ -> ()
                match addr with
                | SymBinOp (_, BinOpType.APP, SymFuncName "mload", _) ->
                  let symValue = solveInfo.ExpandSymExpr valueTagVar
                  match symValue with
                  | SymNum (_, n) when maybeLen.IsNone && BitVector.isEqualTo n 32UL ->
                    singleDynamicHead <- true
                  | _ -> ()
                  let valueTagVar = SymExpr.toVar symValue |> fun v -> TagVarPublic (pubAddr, v)
                  if isTagVarUsedAsOffset valueTagVar
                     || isSymExprUsedAsOffsetForReturn symValue
                                                           then ()
                  else
                    let ty = fnGetTypeFromTagVar valueTagVar
                    let region = fnGetCalldataReturnRegion pubAddr
                    let valueSymExpr = solveInfo.ExpandSymExpr valueTagVar
                    let isValueNotInteresting =
                      match valueSymExpr with
                      | SymNum (_, v) when BitVector.Modulo(v, BitVector(0x20UL, 256<rt>)).IsZero -> true
                      | _ -> false
                    if region.ContainsKey 0 then ()
                    else if isValueNotInteresting then ()
                    else region[0] <- ty
                | SymBinOp (_, BinOpType.ADD,
                          SymNum (_, bv_off),
                          SymBinOp (_, BinOpType.APP, SymFuncName "mload", _))
                | SymBinOp (_, BinOpType.ADD,
                          SymBinOp (_, BinOpType.APP, SymFuncName "mload", _),
                          SymNum (_, bv_off))
                  when BitVector.isMultipleOfUInt64 bv_off 0x20UL
                       && (maybeLen |> Option.forall (fun len -> BitVector.Lt(bv_off, len).IsTrue))
                  ->
                  let valueSymExpr = solveInfo.ExpandSymExpr valueTagVar
#if TYPEDEBUG
                  match valueSymExpr with
                  | SymBinOp (_, _, SymFuncName "mload", args) ->
                    let [mem;loc]= SymExpr.toList args
                    let var = SymExpr.toVar loc
                    let cpState = fnGetCPStateFromTagVar valueTagVar
                    let ids = fnGetPhiIds cpState var
                    let exprs = fnTryGetPhiArgSymExprs cpState loc
                    ()
                  | _ -> ()
#endif
                  let fnResolveAliasToGetTagVars valueSymExpr =
                    match valueSymExpr with
                    | SymBinOp (_, _, SymFuncName "mload", SymExprList (_, [ symInMem; symAddr ]))
                      when not symAddr.IsSymNum
                      ->
                      let rec fnHandleAddr acc visited symAddr =
                        match symAddr with
                        | SymVar var when Set.contains var visited ->
                          acc
                        | SymVar var ->
                          let visited = Set.add var visited
                          let bundle = solveInfo.PubFuncInfos[pubAddr]
                          let exprs = fnTryGetPhiArgSymExprs bundle symAddr
                          match exprs with
                          | None -> []
                          | Some exprs ->
                            exprs
                            |> Seq.fold (fun acc symExpr -> fnHandleAddr acc visited symExpr) acc
                        | SymBinOp (_, BinOpType.APP, SymFuncName "mload", _)
                        | SymBinOp (_, BinOpType.ADD, _, SymBinOp (_, BinOpType.APP, SymFuncName "mload", _))
                        | SymBinOp (_, BinOpType.ADD, SymBinOp (_, BinOpType.APP, SymFuncName "mload", _), _)
                          ->
                          let mptrExprAndOff =
                            match SymExpr.constantFolding symAddr with
                            | SymBinOp (_, BinOpType.ADD, mptrExpr, SymNum (_, bv_off))
                            | SymBinOp (_, BinOpType.ADD, SymNum (_, bv_off), mptrExpr) ->
                              Some <| (mptrExpr, bv_off.BigValue)
                            | SymBinOp (_, BinOpType.APP, SymFuncName "mload", _) ->
                              Some <| (symAddr, 0I)
                            | _ -> None
                          match mptrExprAndOff with
                          | None -> []
                          | Some (mptrExpr, off) ->
                            let tagVar = TagVarPublic (pubAddr, mptrExpr |> SymExpr.toVar)
                            match fnTryGetRootMemVarFromFreePtrTagVar tagVar with
                            | None ->  []
                            | Some rootFreeMemVar ->
                              let upperBoundId = rootFreeMemVar.Identifier
                              let currId = symInMem |> SymExpr.toVar |> fun v -> v.Identifier
                              let relatedMemTags = backwardSliceToGatherFreeMemStoreTags pubAddr currId upperBoundId
                              relatedMemTags
                              |> Seq.tryPick (fun memTag ->
                                match memTag with
                                | TagHasFreeMemStore (_, addrTagVar, valueTagVar) ->
                                  match solveInfo.ExpandSymExpr addrTagVar |> SymExpr.constantFolding with
                                  | SymBinOp (_, BinOpType.APP, SymFuncName "mload", _)
                                    when off = 0I ->
                                    Some valueTagVar
                                  | SymBinOp (_, BinOpType.ADD,
                                              SymNum (_, bv_off),
                                              SymBinOp (_, BinOpType.APP, SymFuncName "mload", _))
                                  | SymBinOp (_, BinOpType.ADD,
                                              SymBinOp (_, BinOpType.APP, SymFuncName "mload", _),
                                              SymNum (_, bv_off))
                                    when bv_off.BigValue = off ->
                                    Some valueTagVar
                                  | _ -> None
                                | _ -> None)
                              |> function
                                | None -> []
                                | Some foundRecentValueTagVar ->
                                  [foundRecentValueTagVar]
                        | _ -> []
                      fnHandleAddr [] Set.empty symAddr
                    | _ -> []
                  let foundValueTagVars =
                    fnResolveAliasToGetTagVars valueSymExpr

                  let foundValueTagVars = valueTagVar :: foundValueTagVars

                  for foundValueTagVar in foundValueTagVars do
                    match foundValueTagVar with
                    | valueTagVar ->
                      let tags = solveInfo.GetTagsFromTagVar valueTagVar
                      for tag in tags do
                        match tag with
                        | TagEqualsTo dstVar ->
                          match dstVar with
                          | TagVarSym (SymLoc.MLoad (_, (SymLoc.FreeMemPtr _ as symLocPtr))) ->
                            let tagVarPtr = TagVarSym symLocPtr
                            let ty = fnGetTypeFromTagVar tagVarPtr
                            let region = fnGetCalldataReturnRegion pubAddr
                            let off = BitVector.ToInt32 bv_off
                            if off = 0 && ty = TyBytes then ()
                            else if ty = TyTop then ()
                            else if (match maybeLen with None -> false | Some bv_len -> BitVector.Ge(bv_off,  bv_len).IsTrue) then
                              ()
                            else
                              region[off] <- ty
                          | _ -> ()
                        | _ -> ()

                    let e= solveInfo.ExpandSymExpr foundValueTagVar
                    match e with
                    | SymBinOp (_, BinOpType.SUB,
                                SymBinOp (_, BinOpType.ADD, mptr, SymNum (_, bv_off)),
                                mptr_2)
                    | SymBinOp (_, BinOpType.SUB,
                                SymBinOp (_, BinOpType.ADD, SymNum (_, bv_off), mptr),
                                mptr_2)
                      when mptr = mptr_2 ->
                      ()
                    | SymVar _ ->
                      let symExprs = getPossibleSymExprsFromPhiSymVar solveInfo pubAddr e
                      let fnIsBytesPattern symExpr =
                        match symExpr with
                        | SymBinOp (_, BinOpType.AND,
                                    SymBinOp (_, BinOpType.DIV,
                                            SymBinOp (_, _, SymFuncName "sload", _),
                                            SymNum (_, bv_2)),
                                    SymNum (_, bv_0x7f))
                          when BitVector.isEqualTo bv_2 2UL && BitVector.isEqualTo bv_0x7f 0x7fUL -> true
                        | SymBinOp (_, BinOpType.AND,
                                    SymBinOp (_, BinOpType.SHR,
                                            SymBinOp (_, _, SymFuncName "sload", _),
                                            SymNum (_, bv_1)),
                                    SymNum (_, bv_0x7f))
                          when BitVector.isEqualTo bv_1 1UL && BitVector.isEqualTo bv_0x7f 0x7fUL -> true
                        | _ -> false
                      let hasBytesPattern = symExprs |> Seq.exists fnIsBytesPattern
                      if not hasBytesPattern then
                        let ty = fnGetTypeFromTagVar valueTagVar
                        let region = fnGetCalldataReturnRegion pubAddr
                        let off = BitVector.ToInt32 bv_off
                        if region.ContainsKey off then ()
                        else region[off] <- ty
                      else
                        let region = fnGetCalldataReturnRegion pubAddr
                        let off = BitVector.ToInt32 bv_off
                        region[off] <- TyString

                    | SymBinOp (_, BinOpType.DIV,
                              SymBinOp (_, BinOpType.AND,
                                      (SymBinOp (_, _, SymFuncName "sload", sloadArgs) as sloadSymExpr),
                                      _),
                              SymNum (_, bv_0x2))
                    | SymBinOp (_, BinOpType.DIV,
                              SymBinOp (_, BinOpType.AND,
                                      _,
                                      (SymBinOp (_, _, SymFuncName "sload", sloadArgs) as sloadSymExpr)),
                              SymNum (_, bv_0x2))
                      when BitVector.isEqualTo bv_0x2 0x2 ->
                      ()
                      let [symSloadBaseAddrExpr]= sloadArgs |> SymExpr.toList
                      let sloadBaseAddrSymLoc = solveInfo.ConvertToStorageSymLoc pubAddr symSloadBaseAddrExpr
                      let sloadBytesSymLoc = (SymLoc.Hash ([sloadBaseAddrSymLoc]) + SymLoc.PlaceHolder)
                      let sloadBytesTagVar = TagVarSym sloadBytesSymLoc
                      let ty = fnGetTypeFromTagVar sloadBytesTagVar
                      if ty = TyBytes then
                        let region = fnGetCalldataReturnRegion pubAddr
                        let off = BitVector.ToInt32 bv_off
                        region[off] <- TyBytes
                      else
                        let ty = fnGetTypeFromTagVar valueTagVar
                        let region = fnGetCalldataReturnRegion pubAddr
                        let off = BitVector.ToInt32 bv_off
                        if region.ContainsKey off then ()
                        else region[off] <- ty
                    | SymBinOp (_, BinOpType.MUL,
                                 SymBinOp (_, BinOpType.DIV,
                                           (SymBinOp (_, BinOpType.APP, SymFuncName "sload", _) as symSload),
                                           SymNum (_, bv_div)),
                                 SymNum (_, bv_mul))
                      when BitVector.isEqualTo bv_div 0x100UL
                        && BitVector.isEqualTo bv_mul 0x100UL
                      ->
                      let sloadSymLoc = solveInfo.ConvertToStorageSymLoc pubAddr symSload
                      let ty = fnGetTypeFromTagVar <| TagVarSym sloadSymLoc
                      ()
                    | valueSymExpr ->
                      let ty = fnGetTypeFromTagVar valueTagVar
                      let region = fnGetCalldataReturnRegion pubAddr
                      let off = BitVector.ToInt32 bv_off
                      if false&& off % 0x20 = 0 then
                        ()
                      elif region.ContainsKey off then ()
                      elif (match maybeLen with None -> false | Some bv_len -> BitVector.Ge(bv_off,  bv_len).IsTrue) then
                        ()
                      else region[off] <- ty
                    ()
                | otherSymExpr ->

                    ()
              | _ -> ()
            let payload = fnGetCalldataReturnRegion pubAddr
            for first, tail in heads do
              match tail with
              | SymBinOp (_, BinOpType.ADD, p, SymNum (_, n))
              | SymBinOp (_, BinOpType.ADD, SymNum (_, n), p)
                when SymExpr.isFreePtr p && n.BigValue > 32I && n.BigValue < 32768I
                     && n.BigValue % 32I = 0I && maybeLen.IsNone ->
                let boundary = BitVector.ToInt32 n
                if first < boundary && payload.ContainsKey boundary then
                  let ty = payload[boundary]
                  payload.Remove boundary |> ignore
                  for off in 0 .. 32 .. boundary - 32 do
                    if not (payload.ContainsKey off) then payload[off] <- TyTop
                  for off, _ in heads do
                    if off >= first && off < boundary then
                      payload[off] <-
                        match ty with
                        | TyArray _ when first = off -> ty
                        | _ -> TyString
              | _ -> ()
            if singleDynamicHead && payload.Count = 1 && payload.ContainsKey 32 then
              match payload[32] with
              | TyTop | TyUInt 256 | TyBytes -> payload[32] <- TyString
              | _ -> ()
          let region = fnGetCalldataReturnRegion pubAddr
          if maybeLen.IsNone && region.Count = 1 then
            for off in region.Keys |> Seq.toArray do
              if region[off] = TyBytes then region[off] <- TyString
          if region.Count = 0 then
            let mutable i = 0
            match maybeLen with
            | None -> ()
            | Some returnRegionLen ->
              let returnRegionLen = BitVector.ToInt32 returnRegionLen
              while i < returnRegionLen do
                region[i] <- TyTop
                i <- i + 0x20
        | _ -> ()

    for pubAddr in solveInfo.PubFuncInfos.Keys do
      let calldataRegion = fnGetCalldataRegion pubAddr
      let args =
        calldataRegion
        |> Seq.sortBy (fun (KeyValue (addr, _)) -> addr)
        |> Seq.map (fun (KeyValue (_addr, ty)) -> ty.ToString ())
        |> Seq.toList
      let rets =
        match returnMemoryRegions.TryGetValue pubAddr with
        | false, _ -> []
        | true, returnMemoryRegion ->
          returnMemoryRegion
          |> Seq.sortBy (fun (KeyValue (off, _)) -> off)
          |> Seq.filter (fun (KeyValue (addr, _)) -> addr % 0x20 = 0)
          |> Seq.map (fun (KeyValue (_off, ty)) -> ty.ToString ())
          |> Seq.toList
      let info =
        { Addr = pubAddr
          Offset = 0UL
          Kind = "pub"
          Params = args
          Returns = rets }
      (finalFuncTypes: List<_>).Add info

    let elementsOf = SolveMemory.createArrayElementLookup solveInfo
    let refineArray = refinePrivateArray solveInfo fnGetTypeFromTagVar elementsOf
    for (KeyValue (privAddr, infos)) in perPrivFunc do
      let args = List ()
      let rets = List ()
      for info in infos |> Seq.sortBy (fun (_, nth, _) -> nth) do
        let isParam, nth, ty = info
        let ty = refineArray (TagVarPrivate (privAddr, nth, isParam)) ty
        if isParam then args.Add <| ty.ToString ()
        else rets.Add <| ty.ToString ()
      let info =
        { Addr = privAddr
          Offset = 0UL
          Kind = "priv"
          Params = args |> Seq.toList
          Returns = rets |> Seq.toList }
      finalFuncTypes.Add info
    for (KeyValue ((slot, off), ty)) in
      storageRegions
      |> Seq.filter (fun (KeyValue ((slot, bitmask), ty)) -> BitVector.isFitIntoUInt64 slot) do
      let info =
        { Addr = BitVector.ToUInt64 slot
          Offset = off
          Kind = "stor"
          Params = [ ty.ToString () ]
          Returns = [] }
      finalFuncTypes.Add info

#if !TYPEDEBUG
    let showResult =
      false
#else
    let showResult =
      true
#endif

    if showResult then
      finalFuncTypes
      |> Seq.sortBy (fun info -> info.Addr, info.Offset)
      |> Seq.iter (fun info ->
        let addr = info.Addr
        let offset = info.Offset
        let kind = info.Kind
        let args = info.Params
        let rets = info.Returns
        if kind = "stor" then
          printfn "stor %d (%d): %A" addr offset args[0]
        else
          printfn "func %x (%s): %A -> %A" addr kind args rets)
      storageRegions
      |> Seq.sortBy (fun (KeyValue ((slot, off), _)) -> (slot.BigValue, off))
      |> Seq.iter (fun (KeyValue ((slot, off), ty)) ->
        printfn "slot %A (%A): %A" slot off <| ty.ToString ())

  let collectArgRetInfosFromPrivFunc (bld: ICFGBuildable<EVMFuncUserContext, _>)
                                     (m: Dictionary<_, _>) =
    let addr = bld.EntryPoint
    let noRetStatus = bld.Context.NonReturningStatus
    let isRet = noRetStatus.IsNotNoRet
    let returnOff =
      match noRetStatus with
      | NotNoRet -> - int bld.Context.UserContext.ReturnTargetStackOff
      | _ -> -0xdeadbeef
    let returnValueOff =
      match noRetStatus with
      | NotNoRet -> - int bld.Context.UserContext.StackPointerDiff.Value
      | _ -> -0xdeadbeef
    let reads = Dictionary ()
    let stores = Dictionary ()
    let worklist = Stack ()
    let super = superCFGManager.GetSuperCFG addr
    dataFlowManager.RegisterCFG addr super
    let dfInfo = dataFlowManager.GetDataFlowInfo addr
    let ssa = dfInfo.SSACFG
    let root = ssa.SingleRoot
    let visited = HashSet ()
    worklist.Push root
    while worklist.Count > 0 do
      let v = worklist.Pop ()
      visited.Add v |> ignore
      let ssaStmts = v.VData.Internals.Statements
      let revSSAStmts = Array.rev ssaStmts
      for pp, stmt in revSSAStmts do
        match stmt with
        | Def (_var, Var { Kind = StackVar (_, off); Identifier = 0 }) ->
          reads[off] <- pp, addr, off
        | Def ({ Kind = StackVar (_, off); Identifier = _varId }, _e) ->
          stores[off] <- pp, addr, off
        | _ -> ()
      let succs = ssa.GetSuccs v
      for succ in succs do
        if not <| visited.Contains succ then
          worklist.Push succ
    let addInfo pp info =
      let m'=
        match m.TryGetValue pp with
        | false, _ ->
          let lst = Dictionary ()
          m[pp] <- lst
          lst
        | true, lst -> lst
      let lst =
        match m'.TryGetValue addr with
        | false, _ ->
          let lst = List ()
          m'[addr] <- lst
          lst
        | true, lst -> lst
      lst.Add info
    reads
    |> Seq.filter (fun (KeyValue (off, (_, _, _off))) -> off <> returnOff)
    |> Seq.iter (fun (KeyValue (off, (pp, addr, _off))) ->
      addInfo pp (PrivArgInfo (pp, addr, off)))
    if isRet then
      let finalOff = returnValueOff
      stores
      |> Seq.filter (fun (KeyValue (off, (_, _, _))) ->
        off <= finalOff && off >= returnOff)
      |> Seq.iter (fun (KeyValue (off, (pp, addr, _))) ->
        addInfo pp (PrivRetInfo (pp, addr, off)))

  let collectArgRetInfosFromPrivFuncs privAddrs =
    let m = Dictionary ()
    for privAddr in privAddrs do
      let bld = brew.Builders[privAddr]
      let usrCtx = bld.Context.UserContext
      if usrCtx.IsSharedRegion || usrCtx.IsPublicFunction then ()
      else
        collectArgRetInfosFromPrivFunc bld m
    m

  let collectTagsFromPublicFunctions privArgRetInfos
                                     (perVarTags: Dictionary<_, _>)
                                     (perPubFuncDataFlows: Dictionary<_, _>)
                                     (varDisjointSet: DisjointSet<_>)
                                     privAddrs
                                     pubAddrs =
    let useParallel = false
    let mutable extractTime = 0L
    if useParallel then

      Terminator.impossible ()
    else
      pubAddrs
  #if TYPEDEBUG
      |> Seq.filter (fun pubAddr -> match filterAddr with | None -> true | Some filterAddr -> pubAddr = filterAddr)
  #endif
      |> Seq.iter (fun pubAddr ->
        let sw = System.Diagnostics.Stopwatch.StartNew ()
        let super = superCFGManager.GetSuperCFG pubAddr
        dataFlowManager.RegisterCFG pubAddr super
        let funcInfo = dataFlowManager.GetDataFlowInfo pubAddr
        Extract.extractTagsFromPub brew privAddrs funcInfo privArgRetInfos
                                   perVarTags varDisjointSet
        extractTime <- extractTime + sw.ElapsedMilliseconds
        perPubFuncDataFlows[pubAddr] <- funcInfo
        ())
      if gapAsRoots then
        let covered = HashSet<uint64> ()
        for pubAddr in pubAddrs do
          let super = superCFGManager.GetSuperCFG pubAddr
          for v in super.Vertices do
            covered.Add v.VData.Internals.PPoint.Address |> ignore
        for privAddr in privAddrs do
          let usr = brew.Builders[privAddr].Context.UserContext
          if not (covered.Contains privAddr) && not usr.IsSharedRegion
             && not usr.IsPublicFunction then
            let funcInfo = dataFlowManager.GetDataFlowInfo privAddr
            Extract.extractTagsFromPub brew privAddrs funcInfo privArgRetInfos
                                       perVarTags varDisjointSet
            perPubFuncDataFlows[privAddr] <- funcInfo
#if DEBUG
    printfn "[+] extract tags from public functions: %d ms" extractTime
#endif

  let run priv pub fallbackAddr =
    let privAddrs, pubAddrs = priv, pub
    let funcTypes = List ()
#if DEBUG
    printfn "[+] collect priv arg and ret infos..."
    let sw = System.Diagnostics.Stopwatch.StartNew ()
#endif
    let privArgRetInfos = collectArgRetInfosFromPrivFuncs privAddrs
#if DEBUG
    printfn "[+] collect priv arg and ret infos done: %d ms" sw.ElapsedMilliseconds
#endif
    let perPubFuncDataFlows = Dictionary ()
    let perVarTags = Dictionary ()
    let sw = System.Diagnostics.Stopwatch.StartNew ()

    let varDisjointSet = DisjointSet ()
#if DEBUG
    printfn "[+] collect tags from public functions..."
#endif
    collectTagsFromPublicFunctions privArgRetInfos perVarTags
                                   perPubFuncDataFlows varDisjointSet privAddrs
                                   pubAddrs
    sw.Stop ()
#if DEBUG
    printfn "[+] collect tags done: %d ms" sw.ElapsedMilliseconds
#endif
#if DEBUG
    printfn "[+] collect tags from public functions..."
#endif
    let sw = System.Diagnostics.Stopwatch.StartNew ()
    let solveInfo = SolveInfo (perVarTags, varDisjointSet, perPubFuncDataFlows)
    Solve.solveConstraints solveInfo
    sw.Stop ()
#if DEBUG
    printfn "[+] solve done: %d ms" sw.ElapsedMilliseconds
#endif
    let sw = System.Diagnostics.Stopwatch.StartNew ()
    inferTypes solveInfo privArgRetInfos funcTypes
    sw.Stop ()
#if DEBUG
    printfn "[+] infer done: %d ms" sw.ElapsedMilliseconds
#endif
    match fallbackAddr with
    | None ->
      funcTypes
      |> Seq.toList
    | Some fallbackAddr ->
      funcTypes
      |> Seq.filter (fun funcType -> funcType.Addr <> fallbackAddr)
      |> Seq.toList

  member __.GapAsRoots with set (v: bool) = gapAsRoots <- v

  member __.Run priv pub fallbackAddr =
    run priv pub fallbackAddr
