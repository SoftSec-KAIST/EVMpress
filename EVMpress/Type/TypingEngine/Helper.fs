[<AutoOpenAttribute>]
module Engine.Helper

open System.Collections.Generic
open B2R2
open B2R2.BinIR.SSA
open B2R2.MiddleEnd.DataFlow
open TypeRecTypes
open B2R2.BinIR
open EVMpress.Type
open Engine.Expressions
open Engine.Numeric

module Expr =
  let toVar = function
    | Var var -> var
    | _ -> failwith "Unexpected expression"

[<AutoOpen>]
module SSAHelper =
  let rec findRootVar (cpState: FakeCPState) var =
    match cpState.SSAEdges.Defs.TryGetValue var with
    | false, _ ->                                          var
    | true, stmt ->
      match stmt with
      | Def (_, e) -> findRootVarAux cpState var e
      | Phi _ -> var
      | _ -> var

  and findRootVarAux cpState var e =
    match e with
    | Var var -> findRootVar cpState var
    | _ -> var

  let isInsCallRelated name =
    match name with
    | "delegatecall"
    | "staticcall"
    | "callcode"
    | "call" -> true
    | _ -> false

[<AutoOpen>]
module EngineLogicHelper =
  let fnGetFuncInfo m addr = (m: Dictionary<_, _>)[addr]
  let fnGetCPState m addr =
    let { CPState = cpState } = (m: Dictionary<_, _>)[addr]
    cpState
  let fnGetPubAddrFromTagVar tagVar =
     match tagVar with
     | TagVarPublic (pubAddr, _) -> pubAddr
     | _ -> Terminator.impossible ()
  let fnGetCPStateFromTagVar m tagVar =
     match tagVar with
     | TagVarPublic (pubAddr, _) -> fnGetCPState m pubAddr
     | _ -> failwith "cannot get CPState from non-public tag var"
  let fnGetSymExpr m tagVar =
    match tagVar with
    | TagVarPublic (pubAddr, var) ->
      let funcInfo = fnGetFuncInfo m pubAddr
      SymExpr.ofExpr funcInfo (Var var)
    | _ -> failwith "cannot get SymExpr from non-public tag var"
  let getPubAddrFromTagVar tagVar =
    match tagVar with
    | TagVarPublic (pubAddr, _) -> pubAddr
    | _ -> failwith "cannot get pub addr from non-public tag var"
  let fnExpandPhiVarsToSymExprs bundle var ids =
    ids
    |> Seq.map (fun id -> SymExpr.ofExpr bundle (Var { var with Identifier = id }))
    |> Seq.toList
  let fnGetPhiIds bundle var =
    let cpState = bundle.CPState
    match cpState.SSAEdges.Defs.TryGetValue var with
    | false, _ -> []
    | true, stmt ->
      match stmt with
      | Phi (_, ids) -> List.ofArray ids
      | _ -> []
  let fnIsPhiVar bundle var =
    let cpState = bundle.CPState
    match cpState.SSAEdges.Defs.TryGetValue var with
    | false, _ -> false
    | true, stmt ->
      match stmt with
      | Phi _ -> true
      | _ -> false
  let fnIsSymExprFreePtr addrExpr =
    match addrExpr with
    | SymBinOp (_, BinOpType.APP, SymFuncName "mload", args) ->
      let args = SymExpr.toList args
      let [ inMemExpr; addrExpr ] = args
      match addrExpr with
      | SymNum (_, bv) when BitVector.isEqualToUInt64 bv 0x40UL -> true
      | _ -> false
    | _ -> false
  let fnTryGetPhiLoopInfo bundle var =
    if fnIsPhiVar bundle var |> not then
      None
    else
      let exprs = fnExpandPhiVarsToSymExprs bundle var <| fnGetPhiIds bundle var
      match exprs with
      | [ SymBinOp (_, BinOpType.ADD, x, delta); init ]
      | [ SymBinOp (_, BinOpType.ADD, delta, x); init ]
      | [ init; SymBinOp (_, BinOpType.ADD, delta, x) ]
      | [ init; SymBinOp (_, BinOpType.ADD, x, delta) ]
          when SymExpr.tryGetVar x = Some var ->
        Some
        <| { Initial = Option.get <| SymExpr.tryGetVar init
             Delta = Option.get <| SymExpr.tryGetVar delta }
      | _ -> None
  let fnTryGetPhiArgSymExprs funcInfo symExpr =
    let cpState = funcInfo.CPState
    let var = SymExpr.tryGetVar symExpr
    match var with
    | None -> None
    | Some var ->
      match cpState.SSAEdges.Defs.TryGetValue var with
      | false, _ -> None
      | true, stmt ->
        match stmt with
        | Phi (_, ids) ->
          let exprs = fnExpandPhiVarsToSymExprs funcInfo var ids
          Some exprs
        | _ -> None

  let rec fnFindDominatingFreeMemVar m funcInfo memVar =
    fnTryFindDominatingFreeMemVarAux m funcInfo Set.empty memVar
    |> Option.get
  and fnTryFindDominatingFreeMemVarAux m funcInfo s memVar =
    let cpState = funcInfo.CPState
    let key = memVar.Identifier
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
                |> Seq.map (fun id -> fnTryFindDominatingFreeMemVarAux m funcInfo s { memVar with Identifier = id })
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
              | BinOp (BinOpType.APP, _, FuncName "mstore", ExprList args) ->
                let [ addr; value ] = args
                let symAddr = SymExpr.ofExpr funcInfo addr
                match symAddr with
                | SymNum (_, bv) when BitVector.isEqualToUInt64 bv 0x40UL -> Some memVar
                | _ -> fnTryFindDominatingFreeMemVarAux m funcInfo s inMemVar
              | _ -> fnTryFindDominatingFreeMemVarAux m funcInfo s inMemVar
            | _ -> failwithf "TODO: invalid mem store stmt: %A" stmt
      m[key] <- retVal
      retVal
  let fnTryGetRootMemVarFromFreePtrVar m funcInfo loc =
    match SymExpr.ofExpr funcInfo (Var loc) with
    | e when fnIsSymExprFreePtr e ->
      match e with
      | SymBinOp (_, BinOpType.APP, SymFuncName "mload", args) ->
        let args = SymExpr.toList args
        let [ inMemExpr; _kLoc ] = args
        let inMem = SymExpr.toVar inMemExpr
        fnTryFindDominatingFreeMemVarAux m funcInfo Set.empty inMem
      | _ -> failwith "this must be an mload expression"
    | _ -> None

  let extractionSet = HashSet<(TagVar * Tag)> ()
  let registerExtraction tagVar tag =
    extractionSet.Add (tagVar, tag)
    |> ignore
  let isRegisteredExtraction tagVar tag =
    extractionSet.Contains (tagVar, tag)

module SymLoc =
  ()
