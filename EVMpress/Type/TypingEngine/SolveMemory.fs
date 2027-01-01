module Engine.SolveMemory

open B2R2.BinIR.SSA
open TypeRecTypes
open Helper
open B2R2.BinIR
open B2R2
open SolveInfo
open EVMpress.Type
open Engine.Expressions
open Engine.Patterns

[<AutoOpen>]
module private SolveMemoryHelper =

  let tryArrayBase pub ptr =
    if SymExpr.isFreePtr ptr then
      SymExpr.tryGetVar ptr |> Option.map (fun v -> TagVarPublic (pub, v))
    else None

  let tryIndexedElement (solveInfo: SolveInfo) addr value =
    match solveInfo.GetSymExpr addr with
    | Add (x, y) ->
      let pub = fnGetPubAddrFromTagVar addr
      match SymExpr.wordIndex x, SymExpr.wordIndex y with
      | Some _, None -> tryArrayBase pub y
      | None, Some _ -> tryArrayBase pub x
      | _ -> None
      |> Option.map (fun ptr -> ptr, value)
    | _ -> None

  let indexArrayElements (solveInfo: SolveInfo) =
    let element = tryIndexedElement solveInfo
    solveInfo.PerVarTags
    |> Seq.collect (fun (KeyValue (var, tags)) ->
      tags |> Seq.choose (function
        | TagMemoryLoad (_, addr) -> element addr var
        | TagRawMemStore (_, addr, value) -> element addr value
        | _ -> None))
    |> Seq.groupBy fst
    |> Seq.map (fun (ptr, entries) -> ptr, Seq.map snd entries)
    |> dict

  let handleMemoryLoad (solveInfo: SolveInfo) currTagVar inMemTagVar addrTagVar =
    let addrSymExpr = solveInfo.GetSymExpr addrTagVar
    let pubAddr = getPubAddrFromTagVar addrTagVar
    let terms = SymExpr.collectAddOperands addrSymExpr
    let offset = terms |> List.sumBy (function Literal n -> n.BigValue | _ -> 0I)
    let vars = terms |> List.filter (function SymNum _ -> false | _ -> true)
    match vars |> List.partition (SymExpr.wordIndex >> Option.isSome) with
    | [_], [freeMemPtr] when SymExpr.isFreePtr freeMemPtr && offset = 32I ->
      let bv_0x20 = BitVector(32, 256<rt>)
      let freeMemPtrVar = freeMemPtr |> SymExpr.toVar
      let freeMemPtrTagVar = TagVarPublic (pubAddr, freeMemPtrVar)
      match tryGetRootMemVarFromFreePtrTagVar solveInfo freeMemPtrTagVar with
      | None -> ()
      | Some rootFreeMemVar ->
        let rootFreeMemId = rootFreeMemVar.Identifier
        let freeMemPtrSymLoc = SymLoc.FreeMemPtr (pubAddr, rootFreeMemId)
        let freeMemPtrSymLocTagVar = TagVarSym freeMemPtrSymLoc
        let elemSymLoc = SymLoc.MLoad (pubAddr, freeMemPtrSymLoc + SymLoc.Const bv_0x20)
        let elemSymLocTagVar = TagVarSym elemSymLoc
        solveInfo.AddEquality currTagVar currTagVar elemSymLocTagVar
        solveInfo.AddTag currTagVar freeMemPtrSymLocTagVar <| TagArray (elemSymLocTagVar, 0)
    | _ -> ()

  let handleTagRawMemStore (solveInfo: SolveInfo) currTagVar inMemTagVar addrTagVar valueTagVar =
    let addrSymExpr = solveInfo.GetSymExpr addrTagVar
    let pubAddr = getPubAddrFromTagVar addrTagVar
    match SymExpr.tryExtractMPtr addrSymExpr with
    | Some baseMPtr ->
      for termSymExpr in SymExpr.collectAddOperands addrSymExpr do
        let termTagVar = TagVarPublic (pubAddr, termSymExpr |> SymExpr.toVar)
        solveInfo.AddTag currTagVar termTagVar TagUsedAsMemStoreOffset
      let properAddrTagVar = baseMPtr |> SymExpr.toVar |> fun v -> TagVarPublic (pubAddr, v)
      match tryGetRootMemVarFromFreePtrTagVar solveInfo properAddrTagVar with
      | None -> ()
      | Some rootFreeMemVar ->
        let rootFreeMemId = rootFreeMemVar.Identifier
#if TYPEDEBUG
        let valueSymExpr = solveInfo.GetSymExpr valueTagVar
        printfn "%A" valueSymExpr
        if rootFreeMemVar.Identifier = 5 then
          ()
#endif
        let rootFreeMemTagVar = TagVarPublic (pubAddr, rootFreeMemVar)
        solveInfo.AddTag currTagVar currTagVar <| TagHasFreeMemStore (rootFreeMemTagVar, addrTagVar, valueTagVar)
    | None -> ()

    let recordStore ptr offset =
      let pointer = TagVarPublic (pubAddr, SymExpr.toVar ptr)
      match tryGetRootMemVarFromFreePtrTagVar solveInfo pointer with
      | None -> ()
      | Some root ->
        let baseLoc = SymLoc.FreeMemPtr (pubAddr, root.Identifier)
        let location =
          match offset with
          | Some n -> baseLoc + SymLoc.Const n
          | None -> baseLoc
        let value = TagVarSym (SymLoc.MLoad (pubAddr, location))
        let target = TagVarSym location
        let baseTag = TagVarSym baseLoc
        let address = TagVarPublic (pubAddr, SymExpr.toVar addrSymExpr)
        solveInfo.AddNewTagVar value
        solveInfo.AddNewTagVar baseTag
        solveInfo.AddNewTagVar target
        solveInfo.AddEquality currTagVar address target
        solveInfo.AddEquality currTagVar value valueTagVar
        solveInfo.AddTag currTagVar baseTag (TagHasPtr target)
        solveInfo.AddTag currTagVar target (TagPtrBelongsTo baseTag)

    match SymExpr.normalizeFreeOffset addrSymExpr with
    | MemoryLoad _ ->
      recordStore addrSymExpr None
    | Add (Literal offset, (MemoryLoad _ as ptr))
    | Add ((MemoryLoad _ as ptr), Literal offset) ->
      recordStore ptr (Some offset)

    | _ -> ()

let internal createArrayElementLookup (solveInfo: SolveInfo) =
  let index = lazy (indexArrayElements solveInfo)
  fun var ->
    let pub = fnGetPubAddrFromTagVar var
    match solveInfo.GetSymExpr var |> tryArrayBase pub with
    | Some ptr ->
      match index.Value.TryGetValue ptr with
      | true, elements -> elements
      | _ -> Seq.empty
    | None -> Seq.empty

let handleMemoryTags (solveInfo: SolveInfo) currTagVar tag =
  match tag with
  | TagRawMemStore (inMemTagVar, addrTagVar, valueTagVar) ->
    handleTagRawMemStore solveInfo currTagVar inMemTagVar addrTagVar valueTagVar
  | TagMemoryLoad (inMemTagVar, addrTagVar) ->
    handleMemoryLoad solveInfo currTagVar inMemTagVar addrTagVar
  | _ -> ()
