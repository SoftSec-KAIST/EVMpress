module Engine.SolveCalldata

open B2R2.BinIR.SSA
open TypeRecTypes
open Helper
open B2R2.BinIR
open B2R2
open SolveInfo
open EVMpress.Type
open Engine.Expressions
open Engine.Numeric
open Engine.Patterns

[<AutoOpen>]
module private SolveCalldataHelper =
  let rec private convertToCallSymLoc pubAddr symExpr =
    match symExpr with
    | Literal bv_loc -> SymLoc.Const bv_loc
    | CalldataLoad args ->
      let [ innerLoc ] = SymExpr.toList args
      match SymExpr.constantFolding innerLoc with
      | Literal bv_offset ->
        SymLoc.CLoad (pubAddr, SymLoc.Const bv_offset)
      | _ -> SymLoc.PlaceHolder
    | Add (x, y) ->
      convertToCallSymLoc pubAddr x + convertToCallSymLoc pubAddr y
    | _ -> SymLoc.PlaceHolder

  let private tryArrayHead pubAddr indexed expr =
    let terms = SymExpr.collectAddOperands expr
    let offset = terms |> List.sumBy (function Literal n -> n.BigValue | _ -> 0I)
    let vars = terms |> List.filter (function SymNum _ -> false | _ -> true)
    let indices, heads = vars |> List.partition (SymExpr.wordIndex >> Option.isSome)
    match heads with
    | [CalldataLoad args]
      when offset = 36I && indices.Length = (if indexed then 1 else 0) ->
      match SymExpr.toList args |> List.map SymExpr.constantFolding with
      | [Literal loc] when loc.BigValue % 32I = 4I ->
        let head = SymLoc.CLoad (pubAddr, SymLoc.Const loc)
        Some (TagVarSym (SymLoc.Const (BitVector(4, 256<rt>)) + head))
      | _ -> None
    | _ -> None

  type private BoundUnit = ElementCount | ByteOffset

  let private validLength n =
    n > 0I && n <= bigint System.Int32.MaxValue

  let private constantBounds (solveInfo: SolveInfo) index =
    let tryBound = function
      | TagLt upper ->
        match solveInfo.GetSymExpr upper |> SymExpr.constantFolding with
        | Literal bound -> Some bound.BigValue
        | _ -> None
      | _ -> None
    solveInfo.GetTagsFromTagVar index
    |> Seq.choose tryBound
    |> Seq.distinct
    |> Seq.toList

  let private addFixedArray (solveInfo: SolveInfo) elem loc baseExpr index unitOfBound =
    match SymExpr.constantFolding baseExpr, SymExpr.tryGetVar index with
    | Literal start, Some v when start.BigValue % 32I = 4I ->
      let pub = getPubAddrFromTagVar loc
      let root = findRootVar (solveInfo.GetCPStateFromTagVar loc) v
      let length =
        match constantBounds solveInfo (TagVarPublic (pub, root)), unitOfBound with
        | [limit], ElementCount -> limit
        | [limit], ByteOffset when limit % 32I = 4I -> (limit - start.BigValue) / 32I
        | _ -> 0I
      if validLength length then
        let array = TagVarSym (SymLoc.CLoad (pub, SymLoc.Const start))
        solveInfo.AddTag elem array (TagArray (elem, int length))
    | _ -> ()

  let private addDynamicArray (solveInfo: SolveInfo) elem pub indexed expr =
    match tryArrayHead pub indexed expr with
    | Some array ->
      solveInfo.AddNewTagVar array
      solveInfo.AddTag elem array (TagArray (elem, 0))
    | None -> ()

  let private (|ArrayPayload|_|) = function
    | Add (Literal offset, ptr)
    | Add (ptr, Literal offset)
      when BitVector.isEqualTo offset 32I -> Some ptr
    | _ -> None

  let private handleArrayLoop (solveInfo: SolveInfo) elem loc pub expr =
    let funcInfo = solveInfo.GetFuncInfoFromTagVar loc
    match fnTryGetPhiLoopInfo funcInfo (SymExpr.toVar expr) with
    | Some loop ->
      let initial = solveInfo.GetSymExpr (TagVarPublic (pub, loop.Initial))
      let delta = solveInfo.GetSymExpr (TagVarPublic (pub, loop.Delta))
      match delta with
      | Literal stride when stride.BigValue = 32I ->
        addFixedArray solveInfo elem loc initial expr ByteOffset
        addDynamicArray solveInfo elem pub false initial
      | _ -> ()
      match initial, delta with
      | ArrayPayload ptr, Literal stride when BitVector.isEqualTo stride 32I ->
        let array = TagVarSym (convertToCallSymLoc pub ptr)
        solveInfo.AddTag elem array (TagArray (elem, 0))
      | _ -> ()
    | None -> ()

  let handleTagCalldataLoad (solveInfo: SolveInfo) currTagVar locTagVar =
    let symExpr = solveInfo.GetSymExpr locTagVar
    let pubAddr = getPubAddrFromTagVar locTagVar
    match symExpr with
    | Add (x, y) ->
      match SymExpr.wordIndex x, SymExpr.wordIndex y with
      | Some i, None -> addFixedArray solveInfo currTagVar locTagVar y i ElementCount
      | None, Some i -> addFixedArray solveInfo currTagVar locTagVar x i ElementCount
      | _ -> ()
    | _ -> ()
    addDynamicArray solveInfo currTagVar pubAddr true symExpr
    match symExpr with
    | SymVar _ -> handleArrayLoop solveInfo currTagVar locTagVar pubAddr symExpr
    | _ ->
      match SymExpr.constantFolding symExpr with
      | Literal offset ->
        let address = SymLoc.Const offset
        let location = TagVarSym address
        solveInfo.AddNewTagVar location
        solveInfo.AddEquality currTagVar locTagVar location
        let value = TagVarSym (SymLoc.CLoad (pubAddr, address))
        solveInfo.AddNewTagVar value
        solveInfo.AddEquality currTagVar currTagVar value
      | _ -> ()

  let private tryFreeMemLocation (solveInfo: SolveInfo) pub ptr =
    let tag = TagVarPublic (pub, SymExpr.toVar ptr)
    tryGetRootMemVarFromFreePtrTagVar solveInfo tag
    |> Option.map (fun root -> TagVarSym (SymLoc.FreeMemPtr (pub, root.Identifier)))

  let private handleZeroFill (solveInfo: SolveInfo) curr pub dst target length =
    match target with
    | ArrayPayload ptr when SymExpr.isFreePtr ptr ->
      match tryFreeMemLocation solveInfo pub ptr with
      | Some array ->
        solveInfo.AddNewTagVar array
        solveInfo.AddTag curr array (TagHasType (TyArray (TyTop, 0)))
      | None -> ()
    | ptr when SymExpr.isFreePtr ptr ->
      match SymExpr.wordIndex length with
      | Some (Literal n) when validLength n.BigValue ->
        solveInfo.AddTag curr dst (TagHasType (TyArray (TyTop, int n.BigValue)))
      | _ -> ()
    | _ -> ()

  let private handlePayloadCopy (solveInfo: SolveInfo) curr pub src ptr length =
    match length with
    | CalldataLoad _ ->
      match ptr with
      | Add (Literal offset, CalldataLoad args)
      | Add (CalldataLoad args, Literal offset)
        when BitVector.isEqualTo offset 4I ->
        let [ inner ] = SymExpr.toList args
        match SymExpr.constantFolding inner with
        | SymNum _ ->
          let array = TagVarSym (convertToCallSymLoc pub ptr)
          solveInfo.AddNewTagVar array
          solveInfo.AddTag curr array (TagHasType TyBytes)
        | _ -> ()
      | _ -> ()
    | SymBinOp (_, _, Literal stride, CalldataLoad _)
      when BitVector.isEqualTo stride 32I ->
      let array = TagVarSym (convertToCallSymLoc pub ptr)
      let loc = TagVarPublic (pub, SymExpr.toVar ptr)
      solveInfo.AddNewTagVar array
      solveInfo.AddNewTagVar loc
      solveInfo.AddEquality curr loc array
      let value = TagVarSym (SymLoc.CLoad (pub, convertToCallSymLoc pub src))
      solveInfo.AddNewTagVar value
      solveInfo.AddEquality curr curr array
    | _ -> ()

  let handleTagCalldataCopy2 (solveInfo: SolveInfo) currTagVar dstTagVar srcTagVar lenTagVar =
    let dstSymExpr = solveInfo.GetSymExpr dstTagVar
    let srcSymExpr = solveInfo.GetSymExpr srcTagVar
    let lenSymExpr = solveInfo.GetSymExpr lenTagVar
    let pubAddr = getPubAddrFromTagVar dstTagVar
    match tryArrayHead pubAddr false srcSymExpr, SymExpr.wordIndex lenSymExpr with
    | Some array, Some (CalldataLoad args) ->
      match SymExpr.toList args with
      | [basePtr] when TagVarSym (convertToCallSymLoc pubAddr basePtr) = array ->
        solveInfo.AddNewTagVar array
        solveInfo.AddTag currTagVar array (TagHasType (TyArray (TyTop, 0)))
      | _ -> ()
    | _ -> ()
    match srcSymExpr with
    | CalldataSize ->
      handleZeroFill solveInfo currTagVar pubAddr dstTagVar dstSymExpr lenSymExpr
    | ArrayPayload ptr ->
      handlePayloadCopy solveInfo currTagVar pubAddr srcSymExpr ptr lenSymExpr
    | _ -> ()
    match dstSymExpr with
    | ArrayPayload ptr when SymExpr.isFreePtr ptr ->
      match tryArrayHead pubAddr false srcSymExpr with
      | Some array ->
        match tryFreeMemLocation solveInfo pubAddr ptr with
        | Some location -> solveInfo.AddEquality currTagVar location array
        | None -> ()
      | None -> ()
    | _ -> ()

let handleCalldataTags (solveInfo: SolveInfo) currTagVar tag =
  match tag with
  | TagCalldataLoad locTagVar ->
    handleTagCalldataLoad solveInfo currTagVar locTagVar
  | TagCalldataCopy2 (dstTagVar, srcTagVar, lenTagVar) ->
    handleTagCalldataCopy2 solveInfo currTagVar dstTagVar srcTagVar lenTagVar
  | _ -> ()
