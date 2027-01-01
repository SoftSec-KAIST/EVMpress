module Engine.Solve

open System.Collections.Generic

open B2R2
open B2R2.BinIR
open B2R2.BinIR.SSA

open TypeRecTypes
open SolveInfo
open EVMpress.Type
open Engine.Expressions
open Engine.Patterns

let rt = 256<rt>

let private handleMemorySymLoc (solveInfo: SolveInfo) currTagVar =
  match currTagVar with
  | TagVarSym (SymLoc.FreeMemPtr (pub, _) as ptr) ->
    let payload = ptr + SymLoc.Const (BitVector(0x20UL, rt))
    let loadTags loc =
      solveInfo.GetTagsFromTagVar (TagVarSym (SymLoc.MLoad (pub, loc)))
    let inspectPayload (length: BitVector option) =
      for tag in loadTags payload do
        match tag with
        | TagEqualsTo value ->
          match solveInfo.GetSymExpr value, length with
          | ShiftLeft (SymNum _, Literal shift), Some n
            when shift + n * 8UL = BitVector(0x100UL, rt) ->
            solveInfo.AddTag currTagVar (TagVarSym ptr) (TagHasType TyBytes)
          | _ -> ()
        | _ -> ()
    for tag in loadTags ptr do
      match tag with
      | TagEqualsTo dst ->
        match solveInfo.GetSymExpr dst with
        | Literal length -> inspectPayload (Some length)
        | CalldataLoad _ -> inspectPayload None
        | _ -> ()
      | _ -> ()
  | _ -> ()

let private mergePendingTags (solveInfo: SolveInfo) currVar =
  match solveInfo.PerVarTempTags.TryGetValue currVar with
  | false, _ -> ()
  | true, tags ->
    match solveInfo.PerVarTags.TryGetValue currVar with
    | false, _ ->
      let tags' = HashSet ()
      tags'.UnionWith tags
      solveInfo.PerVarTags[currVar] <- tags'
    | true, tags' ->
      tags'.UnionWith tags
    solveInfo.PerVarTempTags[currVar].Clear ()

let private propagateEqualities (solveInfo: SolveInfo) currVar =
  match solveInfo.PerVarTags.TryGetValue currVar with
  | false, _ -> ()
  | true, tags ->
    for tag in tags do
      match tag with
      | TagEqualsTo dstVar when dstVar <> currVar ->
        for tag' in tags do
          if tag'.IsTagEqualsTo |> not then
            solveInfo.AddTagBase currVar dstVar tag' false
      | _ -> ()

let solveConstraints (solveInfo: SolveInfo) =
  solveInfo.InitWorklist ()

  while not <| solveInfo.Worklist.IsEmpty do
    let currVar = solveInfo.Worklist.Dequeue ()
    let untouchedTags = solveInfo.PopUntouchedTags currVar

    handleMemorySymLoc solveInfo currVar

    for untouchedTag in untouchedTags do
      match untouchedTag with
      | TagEqualsTo dstVar ->
        for tag in untouchedTags do
          if not tag.IsTagEqualsTo then solveInfo.AddTag currVar dstVar tag
      | _ -> ()

      SolveMemory.handleMemoryTags solveInfo currVar untouchedTag
      SolveStorage.handleStorageTags solveInfo currVar untouchedTag
      SolveCalldata.handleCalldataTags solveInfo currVar untouchedTag

    mergePendingTags solveInfo currVar
    propagateEqualities solveInfo currVar
