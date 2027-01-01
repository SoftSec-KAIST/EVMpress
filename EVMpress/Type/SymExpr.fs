module Engine.Expressions

open B2R2.BinIR.SSA
open B2R2.BinIR
open B2R2
open Engine.Numeric
open EVMpress.Type

module SymExpr =
  let isUninterestingVar v =
    match v with
    | { Kind = RegVar (_, _, name) }
        when name = "SP"
          || name = "PC"
          || name = "GAS" -> true
    | _ -> false

  let tryGetVar e =
    match e with
    | SymVar v -> Some v
    | SymNum (v, _) -> v
    | SymLoad (v, _, _) -> v
    | SymStore (v, _, _, _) -> v
    | SymCast (v, _, _) -> v
    | SymRelOp (v, _, _, _) -> v
    | SymBinOp (v, _, _, _) -> v
    | SymUnOp (v, _, _) -> v
    | SymExtract (v, _) -> v
    | SymIte (v, _, _, _) -> v
    | SymExprList (v, _) -> v
    | SymFuncName _ -> None
    | SymNil -> None

  let toVar e = tryGetVar e |> Option.get

  let ofList l = SymExprList (None, l)

  let toList (args: SymExpr) =
    match args with
    | SymExprList (_, args) -> args
    | _ -> failwith "invalid app arg format"

  let rec private convert (bundle: PerFuncDataFlowInfo) recentVar e =
    match e with
    | Var var ->
      match bundle.SymExprMemo.TryGetValue var with
      | false, _ ->
        let symExpr = convertNode bundle recentVar e
        bundle.SymExprMemo[var] <- symExpr
        symExpr
      | true, symExpr -> symExpr
    | _ -> convertNode bundle recentVar e

  and private convertNode (bundle: PerFuncDataFlowInfo) recentVar e =
    match e with
    | Num n -> SymNum (recentVar, n)
    | Var v when isUninterestingVar v -> SymVar v
    | Var v ->
      match bundle.CPState.SSAEdges.Defs.TryGetValue v with
      | true, Def (_, e) -> convert bundle (Some v) e
      | true, Phi (_, ids) ->
        bundle.SymExprMemo[v] <- SymVar v
        let givenId = v.Identifier
        let ids = Array.distinct ids |> Array.filter (fun id -> id <> givenId)
        let exprs =
          ids |> Array.map (fun id ->
            let v = { v with Identifier = id }
            convert bundle None (Var v))
        let exprs' =
          exprs
          |> Array.filter (fun e -> tryGetVar e <> Some v)
        if exprs.Length <> exprs'.Length && exprs'.Length >= 1 && Array.forall (fun x -> x = exprs'[0]) exprs' then
          Array.head exprs'
        else
          SymVar v
      | _ -> SymVar v
    | ExprList exprs ->
      let exprs = List.map (convert bundle None) exprs
      SymExprList (recentVar, exprs)
    | Load (v, rt, e) ->
      let e = convert bundle None e
      SymLoad (recentVar, v, e)
    | Store (v, rt, e1, e2) ->
      let e1 = convert bundle None e1
      let e2 = convert bundle None e2
      SymStore (recentVar, v, e1, e2)
    | Cast (castKind, rt, e) ->
      let e = convert bundle None e
      SymCast (recentVar, castKind, e)
    | RelOp (relOpType, rt, e1, e2) ->
      let e1 = convert bundle None e1
      let e2 = convert bundle None e2
      SymRelOp (recentVar, relOpType, e1, e2)
    | BinOp (binOpType, rt, e1, e2) ->
      let e1 = convert bundle None e1
      let e2 = convert bundle None e2
      SymBinOp (recentVar, binOpType, e1, e2)
    | UnOp (unOpType, rt, e) ->
      let e = convert bundle None e
      SymUnOp (recentVar, unOpType, e)
    | Extract (e, rt, pos) ->
      let e = convert bundle None e
      SymExtract (recentVar, e)
    | Ite (e1, rt, e2, e3) ->
      let e1 = convert bundle None e1
      let e2 = convert bundle None e2
      let e3 = convert bundle None e3
      SymIte (recentVar, e1, e2, e3)
    | FuncName name -> SymFuncName name
    | Undefined (_, name) -> SymUndefined (recentVar, name)

  let ofExpr bundle expr = convert bundle None expr

  let toBitVector = function
    | SymNum (_, bv) -> bv
    | _ -> failwith "Unexpected expression"

  let tryToBitVector = function
    | SymNum (_, bv) -> Some bv
    | _ -> None

  let hasVar = Option.isSome << tryGetVar

  let isFreePtr e =
    match e with
    | SymBinOp (_, BinOpType.APP, SymFuncName "mload", args) ->
      let args = toList args
      match args with
      | [ _; SymNum (_, bv_0x40) ] when BitVector.isEqualTo bv_0x40 0x40 -> true
      | _ -> false
    | _ -> false

  let rec constantFolding e =
    match e with
    | SymBinOp (v, BinOpType.ADD, e1, e2) ->
      let e1' = constantFolding e1
      let e2' = constantFolding e2
      match e1', e2' with
      | SymNum (_, n1), SymNum (_, n2) -> SymNum (v, n1 + n2)
      | _ -> e
    | SymBinOp (v, BinOpType.DIV, e1, e2) ->
      let e1' = constantFolding e1
      let e2' = constantFolding e2
      match e1', e2' with
      | SymNum (_, n1), SymNum (_, n2) -> SymNum (v, n1 / n2)
      | _ -> e
    | SymBinOp (v, _, SymFuncName "exp", args) ->
      let [ d; e ]= toList args
      let e1' = constantFolding d
      let e2' = constantFolding e
      match e1', e2' with
      | SymNum (_, n1), SymNum (_, n2) -> SymNum (v, BitVector.Exp (n1, n2))
      | _ -> e
    | _ -> e

  let wordIndex = function
    | SymBinOp (_, BinOpType.MUL, SymNum (_, n), x)
    | SymBinOp (_, BinOpType.MUL, x, SymNum (_, n)) when n.BigValue = 32I -> Some x
    | SymBinOp (_, BinOpType.SHL, x, SymNum (_, n)) when n.BigValue = 5I -> Some x
    | _ -> None

  let collectAddOperands e =
    let rec loop e acc =
      match e with
      | SymBinOp (_, BinOpType.ADD, e1, e2) -> loop e1 (loop e2 acc)
      | _ -> e :: acc
    loop e []

  let normalizeFreeOffset e =
    match e with
    | SymBinOp (v, BinOpType.ADD, _, _) ->
      let terms = collectAddOperands e
      let offsets = terms |> List.choose (function SymNum (_, n) -> Some n | _ -> None)
      match terms |> List.filter isFreePtr with
      | [ptr] when offsets.Length > 1 && terms.Length = offsets.Length + 1 ->
        let offset = List.reduce (+) offsets
        SymBinOp (v, BinOpType.ADD, ptr, SymNum (None, offset))
      | _ -> e
    | _ -> e

  let rec tryExtractMPtr e =
    match e with
    | SymBinOp (_, BinOpType.APP, SymFuncName "mload", args) ->
      let [ _; loc ]= toList args
      match loc with
      | SymNum (_, bv) when BitVector.isEqualToUInt64 bv 0x40UL -> Some e
      | _ -> None
    | SymBinOp (_, BinOpType.ADD, e1, e2) ->
      match tryExtractMPtr e1 with
      | Some e1 -> Some e1
      | None -> tryExtractMPtr e2
    | _ -> None

  let rec toString e =
    match e with
    | SymNum (_, bv) -> sprintf "%A" bv
    | SymBinOp (_, op, e1, e2) ->
      let opStr = BinOpType.toString op
      let e1Str = toString e1
      let e2Str = toString e2
      sprintf "(%s %s %s)" e1Str opStr e2Str
    | SymUnOp (_, op, e) ->
      let opStr = UnOpType.toString op
      let eStr = toString e
      sprintf "(%s %s)" opStr eStr
    | SymExtract (_, e) ->
      let eStr = toString e
      sprintf "(extract %s)" eStr
    | SymCast (_, op, e) ->
      let opStr = CastKind.toString op
      let eStr = toString e
      sprintf "(%s %s)" opStr eStr
    | SymFuncName name ->
      let nameStr = name
      sprintf "(%s)" nameStr
    | SymVar var ->
      let varStr = var.ToString ()
      sprintf "(%s)" varStr
    | SymRelOp (_, op, e1, e2) ->
      let opStr = RelOpType.toString op
      let e1Str = toString e1
      let e2Str = toString e2
      sprintf "(%s %s %s)" e1Str opStr e2Str
    | SymNil -> "nil"
    | _ -> failwithf "Unexpected SymExpr: %A" e
