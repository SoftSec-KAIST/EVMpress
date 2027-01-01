module Engine.Extract

open System.Collections.Generic

open B2R2
open B2R2.MiddleEnd.BinGraph
open B2R2.MiddleEnd.ControlFlowGraph
open B2R2.BinIR.SSA
open B2R2.MiddleEnd.DataFlow
open B2R2.BinIR
open B2R2.MiddleEnd.ControlFlowAnalysis

open TypeRecTypes
open EVMpress.Type
open Engine.Expressions
open Engine.Numeric
open Engine.Patterns
open B2R2.MiddleEnd
open B2R2.MiddleEnd.ControlFlowAnalysis.Strategies
open EVMpress.Utils

let rec extractTagsFromPub (brew: BinaryBrew<EVMFuncUserContext, _>)
                           (privAddrs: Addr seq)
                           (funcInfo: PerFuncDataFlowInfo)
                           (privArgRetInfos: Dictionary<ProgramPoint, Dictionary<Addr, _>>)
                           (perVarTags: Dictionary<_, _>)
                           (varDisjointSet: DisjointSet<_>)=
  let toSymExpr = SymExpr.ofExpr funcInfo
  let privAddrSet = HashSet privAddrs
  let cpState = funcInfo.CPState
  let pubAddr = funcInfo.EntryPoint
  let ssa = funcInfo.SSACFG
  let entryVertex = ssa.SingleRoot
  let mkTagVar var = TagVarPublic (pubAddr, var)
  let fnAddTag var tag =
    if perVarTags.ContainsKey var then
      let prevTags = perVarTags[var]
      (prevTags: HashSet<_>).Add tag
    else
      let tags = HashSet [ tag ]
      perVarTags[var] <- tags
      true
  let fnAddTagPub var tag =
    let var = mkTagVar var
    if perVarTags.ContainsKey var then
      let prevTags = perVarTags[var]
      (prevTags: HashSet<_>).Add tag |> ignore
    else
      let tags = HashSet ()
      tags.Add tag |> ignore
      perVarTags[var] <- tags
#if TYPEDEBUG
      registerExtraction var tag
#endif

  let fnExpandPhiVarsToSymExprs var ids =
    ids
    |> Seq.map (fun id -> toSymExpr (Var { var with Identifier = id }))
    |> Seq.toList
  let fnGetPhiIds var =
    match cpState.SSAEdges.Defs.TryGetValue var with
    | false, _ -> []
    | true, stmt ->
      match stmt with
      | Phi (_, ids) -> List.ofArray ids
      | _ -> []
  let fnIsPhiVar var =
    match cpState.SSAEdges.Defs.TryGetValue var with
    | false, _ -> false
    | true, stmt ->
      match stmt with
      | Phi _ -> true
      | _ -> false
  let fnTryGetPhiInfo var =
    assert (fnIsPhiVar var)
    let exprs = fnExpandPhiVarsToSymExprs var <| fnGetPhiIds var
    match exprs with
    | [ Add (x, delta); init ]
    | [ Add (delta, x); init ]
    | [ init; Add (delta, x) ]
    | [ init; Add (x, delta) ]
        when SymExpr.tryGetVar x = Some var ->
      Some
      <| { Initial = Option.get <| SymExpr.tryGetVar init
           Delta = Option.get <| SymExpr.tryGetVar delta }
    | _ -> None
  let addNewTagVar tagVar =
    if perVarTags.ContainsKey tagVar then ()
    else perVarTags.Add (tagVar, HashSet ())
  let addEquality var1 var2 =
    fnAddTag var1 <| TagEqualsTo var2 |> ignore
    fnAddTag var2 <| TagEqualsTo var1 |> ignore

  let rec dfs recentPrivAddrs visited vs =
    match vs with
    | [] -> ()
    | (v: IVertex<SSABasicBlock>) :: vs' when Set.contains v.ID visited ->
      dfs recentPrivAddrs visited vs'
    | v :: vs' ->
      let visited = Set.add v.ID visited
      let recentPrivAddrs =
        let currBBLAddr = v.VData.Internals.PPoint.Address
        if privAddrSet.Contains currBBLAddr then
          Set.add currBBLAddr recentPrivAddrs
        else
          recentPrivAddrs
      for pp, stmt in (v: IVertex<SSABasicBlock>).VData.Internals.Statements do
        match privArgRetInfos.TryGetValue pp with
        | true, perPrivAddrInfos ->
          let recentPrivAddrs' =
            recentPrivAddrs
            |> Set.filter (fun addr -> perPrivAddrInfos.ContainsKey addr)
          for recentPrivAddr in recentPrivAddrs' do
            for info in perPrivAddrInfos[recentPrivAddr] do
              match info with
              | PrivArgInfo (_pp, privFuncAddr, off) ->
                let privTagVar = TagVarPrivate (privFuncAddr, off, true)
                match stmt with
                | Def (_, Var incomingVar) ->
                  let incomingTagVar = TagVarPublic (pubAddr, incomingVar)
                  fnAddTag incomingTagVar <| TagSubtypeOf privTagVar |> ignore
                  fnAddTag privTagVar <| TagSupertypeOf incomingTagVar |> ignore

                | _ ->
    #if TYPEDEBUG
                  fnCheckSPMismatch ()
    #endif
                  ()
              | PrivRetInfo (_pp, privFuncAddr, off) ->
                let privTagVar = TagVarPrivate (privFuncAddr, off, false)
                match stmt with
                | Def (var, _) ->
                  let outgoingTagVar = TagVarPublic (pubAddr, var)
                  fnAddTag outgoingTagVar <| TagSubtypeOf privTagVar |> ignore

                  fnAddTag privTagVar <| TagSupertypeOf outgoingTagVar |> ignore
                | _ -> failwith "mismatch 2"
        | _ -> ()
        match stmt with
        | Phi ({ Kind = StackVar _ } as var, ids) ->

          ()

        | Phi (var, ids) when var.Kind = MemVar ->
          ()

        | Def (var, _e) when SymExpr.isUninterestingVar var -> ()
        | Def (var, e) when findRootVar cpState var = var ->
  #if TYPEDEBUG
          let symExpr = toSymExpr e
          printfn "SymExpr-Def (%x): %x - %A" pubAddr pp.Address symExpr
          ()
  #endif
          match e with
          | BinOp (opType, _, e1, e2) when
               opType = BinOpType.ADD
            || opType = BinOpType.SUB
            || opType = BinOpType.DIV
            || opType = BinOpType.MOD
            || opType = BinOpType.SHR
            || opType = BinOpType.SHL
            ->
            let symOperand1 = toSymExpr e1
            let symOperand2 = toSymExpr e2
            match SymExpr.tryGetVar symOperand1 with
            | Some rootVar1 ->
              fnAddTagPub rootVar1 <| TagUsedInArithOp (opType, 1) |> ignore
            | _ -> ()
            match SymExpr.tryGetVar symOperand2 with
            | Some rootVar2 ->
              fnAddTagPub rootVar2 <| TagUsedInArithOp (opType, 2) |> ignore
            | _ -> ()

            fnAddTagPub var  <| TagUsedInArithOp (opType, 0) |> ignore

            ()
          | _ -> ()

          match e with
          | Cast (_, _, RelOp (opType, _, e1, e2)) when
               opType = RelOpType.LT
            || opType = RelOpType.GT
            ->
            let symOperand1 = toSymExpr e1
            let symOperand2 = toSymExpr e2
            let rootVar1 = findRootVar cpState (Option.get (SymExpr.tryGetVar symOperand1))
            let rootVar2 = findRootVar cpState (Option.get (SymExpr.tryGetVar symOperand2))
            fnAddTagPub rootVar1 <| TagUsedAsRelOperand opType |> ignore
            fnAddTagPub rootVar2 <| TagUsedAsRelOperand opType |> ignore

            ()
          | _ -> ()

          let definition = toSymExpr e
          match definition with
          | Add (
              Literal bv_0x1f,
              Divide (
                BitAnd (
                  Subtract (
                    Multiply (
                      Literal bv_0x100,
                      SymCast (
                        _,
                        CastKind.ZeroExt,
                        SymRelOp (
                          None,
                          RelOpType.EQ,
                          BitAnd (
                            Literal bv_0x1,
                            SymBinOp (_, _, SymFuncName "sload", SymExprList (_, [Literal bv_slot]))),
                          SymNum (None, bv_0x0)))),
                    Literal bv_0x1_2),
                  StorageLoad (_, Literal bv_slot_2)),
                Literal bv_0x2))
            when BitVector.isEqualToUInt64 bv_0x1f 0x1fUL
              && BitVector.isEqualToUInt64 bv_0x100 0x100UL
              && bv_0x0.IsZero
              && bv_0x1.IsOne
              && bv_0x1_2.IsOne
              && BitVector.isEqualTo bv_0x2 2
              && bv_slot = bv_slot_2
            ->
            let symLoc = SymLoc.Hash [ SymLoc.Const bv_slot ] + SymLoc.PlaceHolder
            let newTagVar = TagVarSym symLoc
            addNewTagVar newTagVar
            fnAddTag newTagVar <| TagHasType TyBytes |> ignore
          | Divide (
              BitAnd (
                StorageLoad (_, Literal bv_slot),
                Add (
                  BitNot (Literal bv_0x0_1),
                  Multiply (
                    Literal bv_0x100,
                    CastedEquality (CastKind.ZeroExt, None, BitAnd (StorageLoad (_, Literal bv_slot_2), Literal bv_0x1), SymNum (None, bv_0x0_3))))),
              Literal bv_0x2)
            when bv_0x0_1.IsZero
              && bv_0x0_3.IsZero
              && bv_0x1.IsOne
              && BitVector.isEqualTo bv_0x2 2
              && BitVector.isEqualToUInt64 bv_0x100 0x100UL
              && bv_slot = bv_slot_2
            ->
            let symLoc = SymLoc.Hash [ SymLoc.Const bv_slot ] + SymLoc.PlaceHolder
            let newTagVar = TagVarSym symLoc
            addNewTagVar newTagVar
            fnAddTag newTagVar <| TagHasType TyBytes |> ignore
          | Add (
              Divide (
                BitAnd (
                  StorageLoad (_, Literal bv_slot),
                  Add (
                    Multiply (
                      CastedEquality (_, None, BitAnd (StorageLoad (_, Literal bv_slot_2), Literal bv_0x1), SymNum (None, bv_0x0)),
                      Literal bv_0x100),
                    BitNot (Literal bv_0x0_2))),
                Literal bv_0x2),
              Literal bv_0x1f)
            when bv_0x0.IsZero
              && bv_0x0_2.IsZero
              && bv_0x1.IsOne
              && BitVector.isEqualToUInt64 bv_0x1f 0x1fUL
              && BitVector.isEqualToUInt64 bv_0x100 0x100UL
              && BitVector.isEqualTo bv_0x2 2
              && bv_slot = bv_slot_2
            ->
            let symLoc = SymLoc.Hash [ SymLoc.Const bv_slot ] + SymLoc.PlaceHolder
            let newTagVar = TagVarSym symLoc
            addNewTagVar newTagVar
            fnAddTag newTagVar <| TagHasType TyBytes |> ignore
          | _ -> ()

          match definition with
          | Divide (
              SymBinOp (_, BinOpType.APP, SymFuncName "sload", sloadArgs),
              SymBinOp (_, BinOpType.APP, SymFuncName "exp", expArgs)) ->
            let sloadArgs = SymExpr.toList sloadArgs
            let expArgs = SymExpr.toList expArgs
            match sloadArgs, expArgs with
            | [ Literal slotBv ], [ Literal bv_0x100; Literal bv_off ]
              when BitVector.isEqualToUInt64 bv_0x100 0x100UL ->
              let slot = slotBv
              let mask = BitVector.Exp (bv_0x100, bv_off)
              let absolute = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const slot), SymLoc.Const mask)
              let currTagVar = mkTagVar var
              addNewTagVar <| TagVarSym absolute
              addEquality currTagVar <| TagVarSym absolute
            | _ -> ()
          | Divide (
              SymBinOp (_, BinOpType.APP, SymFuncName "sload", sloadArgs),
              Literal bv_0x100)
            when bv_0x100 - 1UL |> BitVector.isBitmask ->
            let sloadArgs = SymExpr.toList sloadArgs
            match sloadArgs with
            | [ Literal slotBv ] ->
              let slot = slotBv
              let mask = bv_0x100
              let absolute = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const slot), SymLoc.Const mask)
              let currTagVar = mkTagVar var
              addNewTagVar <| TagVarSym absolute
              addEquality currTagVar <| TagVarSym absolute
            | _ -> ()
          | Divide (
              StorageLoad (None, Literal bv_slot),
              ShiftLeft (Literal bv_0x1, Literal bv_0xa8))
            when bv_0x1.IsOne
              && BitVector.isMultipleOfUInt64 bv_0xa8 8UL ->
            let slot = bv_slot
            let mask = BitVector.Shl(bv_0x1, bv_0xa8)
            let absolute = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const slot), SymLoc.Const mask)
            let currTagVar = mkTagVar var
            addNewTagVar <| TagVarSym absolute
            addEquality currTagVar <| TagVarSym absolute
          | _ -> ()

          match e with
          | BinOp (BinOpType.APP, _, FuncName "keccak256", _) ->
            fnAddTagPub var <| TagUsedInArithOp (BinOpType.APP, 0)
          | BinOp (BinOpType.APP, _, FuncName "msg.sender", _) ->
            let rootVar = findRootVar cpState var
            fnAddTagPub rootVar <| TagAddress
          | BinOp (BinOpType.APP, _, FuncName "block.number", _)
          | BinOp (BinOpType.APP, _, FuncName "block.coinbase", _)
          | BinOp (BinOpType.APP, _, FuncName "block.basefee", _)
          | BinOp (BinOpType.APP, _, FuncName "block.timestamp", _)
          | BinOp (BinOpType.APP, _, FuncName "selfbalance", _)
          | BinOp (BinOpType.APP, _, FuncName "balancefee", _)
          | BinOp (BinOpType.APP, _, FuncName "block.difficulty", _)
          | BinOp (BinOpType.APP, _, FuncName "extcodehash", _) ->
            let rootVar = findRootVar cpState var
            fnAddTagPub rootVar <| TagHasType (TyUInt 256)
            fnAddTagPub rootVar <| TagUsedInArithOp (BinOpType.APP, 0)
          | BinOp (BinOpType.APP, _, FuncName "tx.origin", _)
          | BinOp (BinOpType.APP, _, FuncName "create", _)
          | BinOp (BinOpType.APP, _, FuncName "create2", _) ->
            let rootVar = findRootVar cpState var
            fnAddTagPub rootVar <| TagAddress
          | Cast (_, _,RelOp (RelOpType.LT, _, e1, e2)) ->
            let symOperand1 = toSymExpr e1
            let symOperand2 = toSymExpr e2
            let rootVar1 = findRootVar cpState (Option.get (SymExpr.tryGetVar symOperand1))
            let rootVar2 = findRootVar cpState (Option.get (SymExpr.tryGetVar symOperand2))
            let tag = TagLt <| mkTagVar rootVar2
            fnAddTagPub rootVar1 tag |> ignore
          | Cast (CastKind.ZeroExt, _, RelOp (RelOpType.EQ, _, _e, num_zero)) ->
            match definition with
            | CastedEquality (CastKind.ZeroExt, _,
                CastedEquality (CastKind.ZeroExt, _, some_value, Literal bv_zero),
                Literal bv_zero_2)
                when bv_zero.IsZero && bv_zero_2.IsZero ->
              let tag = TagDoubleIsZero
              let someValueVar = Option.get (SymExpr.tryGetVar some_value)
              if fnIsPhiVar someValueVar then
                let phiOperandVars = fnGetPhiIds someValueVar |> fnExpandPhiVarsToSymExprs someValueVar
                for phiOperVar in phiOperandVars do
                  let var = Option.get (SymExpr.tryGetVar phiOperVar)
                  fnAddTagPub var <| TagUsedAsHighLevJumpCond |> ignore
              let rootVar = findRootVar cpState someValueVar
              fnAddTagPub rootVar tag
              fnAddTagPub var <| TagHasType TyBool
            | SymCast (_, _, SymRelOp (_, RelOpType.EQ, symOperand1, symOperand2))
              when SymExpr.hasVar symOperand1 && SymExpr.hasVar symOperand2
              ->
              let rootVar1 = findRootVar cpState (Option.get (SymExpr.tryGetVar symOperand1))
              let rootVar2 = findRootVar cpState (Option.get (SymExpr.tryGetVar symOperand2))
              let tagVar1 = mkTagVar rootVar1
              let tagVar2 = mkTagVar rootVar2
              addEquality tagVar1 tagVar2
            | _ -> ()
          | BinOp
              (BinOpType.AND, _, Var var,
               BinOp
                 (BinOpType.SHL, _, Num bv_1,
                  BinOp
                    (BinOpType.SUB, _,
                     BinOp
                       (BinOpType.MUL, _, BinOp (BinOpType.ADD, _, Var varCount, Num bv_1_2),
                        Num bv_0x8), Num bv_1_3)))
            when bv_1.IsOne
              && bv_1_2.IsOne
              && bv_0x8.BigValue = 0x8
              && bv_1_3.IsOne
              && (match brew.Instructions.TryFind pp.Address with
                  | Ok ins -> ins.Disasm().Split(" ")[0] = "signextend"
                  | Error _ -> false) ->
            let rootVar = findRootVar cpState var
            fnAddTagPub rootVar <| TagIsSigned |> ignore
          | BinOp (BinOpType.AND, _, e1, e2) when e1.IsVar && e2.IsVar ->
            let fn e1 e2 symOperand1 symOperand2 =
              match SymExpr.tryGetVar symOperand2 with
              | None -> ()
              | Some e2Var ->
                match symOperand1 with
                | Literal bv
                    when BitVector.isBitmask bv && BitVector.getBitmaskBits bv % 8 = 0 ->
                  let varOper = e2Var |> findRootVar cpState
                  fnAddTagPub varOper <| TagAndWithBitmask bv |> ignore
                  fnAddTagPub varOper <| TagSupertypeOf (mkTagVar var) |> ignore
                  fnAddTagPub var <| TagSubtypeOf (mkTagVar varOper) |> ignore
                | Subtract (Power (_, Literal bv_0x2, Literal bv_0xa0), Literal bv_0x1)
                    when BitVector.isEqualToUInt64 bv_0x2 2UL
                      && BitVector.isEqualToUInt64 bv_0x1 1UL
                      && BitVector.Exp (bv_0x2, bv_0xa0) - bv_0x1 |> BitVector.isBitmask
                  ->
                  let v = e2Var |> findRootVar cpState
                  let bv = BitVector.Exp (bv_0x2, bv_0xa0) - bv_0x1
                  let tag = TagAndWithBitmask (bv)
                  fnAddTagPub v tag |> ignore
                  fnAddTagPub  v <| TagSupertypeOf (mkTagVar var) |> ignore
                  fnAddTagPub var <| TagSubtypeOf (mkTagVar v) |> ignore
                | Subtract (ShiftLeft (Literal bv_0x1, Literal bv_0xa0), Literal bv_0x1_2)
                    when BitVector.isEqualTo bv_0x1 0x1
                      && BitVector.isEqualTo bv_0x1_2 0x1
                      && (BitVector.Shl (bv_0x1, bv_0xa0) - bv_0x1_2) |> BitVector.isBitmask
                  ->
                  let v = e2Var |> findRootVar cpState
                  let bv = BitVector.Shl(bv_0x1, bv_0xa0) - bv_0x1_2
                  let tag = TagAndWithBitmask (bv)
                  fnAddTagPub v tag |> ignore
                  fnAddTagPub  v <| TagSupertypeOf (mkTagVar var) |> ignore
                  fnAddTagPub var <| TagSubtypeOf (mkTagVar v) |> ignore
                | Literal bv ->
                  let v = e2Var |> findRootVar cpState
                  let tag = TagAndWithBitmask (bv)
                  fnAddTagPub v tag |> ignore
                | _ -> ()

            let symOperand1 = toSymExpr e1
            let symOperand2 = toSymExpr e2

            let var1 = Option.get (SymExpr.tryGetVar symOperand1)
            let var2 = Option.get (SymExpr.tryGetVar symOperand2)

            let rootVar1 = findRootVar cpState var1
            let rootVar2 = findRootVar cpState var2

            fnAddTagPub var <| TagAndOp (mkTagVar rootVar1, mkTagVar rootVar2) |> ignore

            match definition with
            | BitAnd (
                Subtract (ShiftLeft (Literal bv_0x1, Literal bv_0xa0), Literal bv_0x1_2),
                StorageLoad (_, Literal bv_slot))
                when BitVector.isEqualTo bv_0x1 0x1UL
                  && BitVector.isEqualTo bv_0xa0 0xa0UL
                  && BitVector.isEqualTo bv_0x1_2 0x1UL ->
              let symLoc = SymLoc.SLoad (SymLoc.Const bv_slot)
              let newTagVar = TagVarSym symLoc
              addNewTagVar newTagVar
              let currTagVar = mkTagVar var
              addEquality newTagVar currTagVar
            | BitAnd (
                ShiftRight (StorageLoad (_, Literal bv_0xd), Literal bv_0x1),
                Literal bv_0x7f) ->
              let symLoc = SymLoc.Hash [ SymLoc.Const bv_0xd ] + SymLoc.PlaceHolder
              let newTagVar = TagVarSym symLoc
              addNewTagVar newTagVar
              fnAddTag newTagVar <| TagHasType TyBytes |> ignore
            | _ -> ()

            fn e1 e2 symOperand1 symOperand2
            fn e2 e1 symOperand2 symOperand1
          | BinOp (BinOpType.APP, _, FuncName "mload", ExprList args) ->
            let [ mem; loc ] = args
            let memVar = Option.get <| SymExpr.tryGetVar (toSymExpr mem)
            let symLoc = toSymExpr loc
            let locVar = Option.get <| SymExpr.tryGetVar symLoc
            fnAddTagPub var <| TagMemoryLoad (mkTagVar memVar, mkTagVar locVar) |>ignore
            match symLoc with
            | Literal bv when BitVector.isEqualTo bv 0x40UL ->
              fnAddTagPub var <| TagIsFreeMemPtr |> ignore
            | _ -> ()
  #if TYPEDEBUG
            printfn "*mload loc: %A" symLoc
  #endif

          | BinOp (BinOpType.APP, _, FuncName "sload", ExprList args) ->
            let loc = List.head args
            let symLoc = toSymExpr loc
            ()
  #if TYPEDEBUG
            printfn "sload: %x %A" pp.Address symLoc
  #endif
            let locVar = Option.get (SymExpr.tryGetVar symLoc)
            fnAddTagPub var <| TagStorageLoad (mkTagVar locVar) |> ignore
          | BinOp (BinOpType.APP, _, FuncName "keccak256", ExprList args) ->
            let [ mem; loc; len ] = args
            let memTagVar = mkTagVar (Option.get <| SymExpr.tryGetVar (toSymExpr mem))
            let locTagVar = mkTagVar (Option.get <| SymExpr.tryGetVar (toSymExpr loc))
            let lenTagVar = mkTagVar (Option.get <| SymExpr.tryGetVar (toSymExpr len))
            fnAddTagPub var <| TagHash (memTagVar, locTagVar, lenTagVar) |> ignore
          | BinOp (BinOpType.APP, _, FuncName fname, ExprList args)
              when isInsCallRelated fname ->
            let addrExpr = List.skip 1 args |> List.head
            let addrVar = Option.get (SymExpr.tryGetVar (toSymExpr addrExpr))
            let tag = TagAddress
            fnAddTagPub addrVar tag |> ignore
            ()
          | BinOp (BinOpType.APP, _, FuncName "msg.data", ExprList args) ->
            let loc = List.head args
            let symLoc = toSymExpr loc
            let locVar = Option.get (SymExpr.tryGetVar symLoc)
            fnAddTagPub locVar <| TagCalldataPtr |> ignore
            fnAddTagPub var <| TagCalldataLoad (mkTagVar locVar) |> ignore
  #if TYPEDEBUG
            printfn "calldataload: %x %A" pp.Address symLoc
            if fnIsPhiVar locVar then
              let phiInfo = fnTryGetPhiInfo locVar
              match phiInfo with
              | Some { Initial = init; Delta = delta } ->
                let initValue = toSymExpr (Var init)
                let deltaValue = toSymExpr (Var delta)
                printfn "calldataload-phi: %x %A %A %A" pp.Address locVar initValue deltaValue
              | _ -> ()
  #endif
          | _ -> ()
          ()
        | ExternalCall (BinOp (BinOpType.APP, _, FuncName fnName, ExprList args), inVars, outVars) ->
          match fnName with
          | "return" ->
            let [ a1; a2 ] = args
            let [ inMemVar ] = inVars
            let loc = a1
            let len = a2
            let locVar = Option.get (SymExpr.tryGetVar (toSymExpr loc))
            let lenVar = Option.get (SymExpr.tryGetVar (toSymExpr len))

            let tag = TagReturn (mkTagVar inMemVar, mkTagVar locVar, mkTagVar lenVar)
            fnAddTagPub inMemVar tag |> ignore

            ()
          | "calldatacopy" ->
            let [ outMem ] = outVars
            let [ dst; src; len ] = args
            let dstVar = Option.get (SymExpr.tryGetVar (toSymExpr dst))
            let srcVar = Option.get (SymExpr.tryGetVar (toSymExpr src))
            let lenVar = Option.get (SymExpr.tryGetVar (toSymExpr len))
            let tag = TagCalldataCopy2 (mkTagVar dstVar, mkTagVar srcVar, mkTagVar lenVar)
            fnAddTagPub outMem tag |> ignore
          | "sstore" ->
            let inMem = List.head inVars
            let outMem = List.head outVars
            let [ addr; value ] = args
            let addrExpr = toSymExpr addr
            let valueExpr = toSymExpr value
            let addrVar = Option.get (SymExpr.tryGetVar addrExpr)
            let valueVar = Option.get (SymExpr.tryGetVar valueExpr)
            fnAddTagPub outMem <| TagStorageStore (mkTagVar addrVar, mkTagVar valueVar)
          | "mstore8"
          | "mstore" ->
            if fnName = "mstore8" then
              ()
            let [ addrExpr; valueExpr ] = args
            let inMem = List.head inVars
            let outMem = List.head outVars
            let inMemTagVar = TagVarPublic (pubAddr, inMem)
            let addrTagVar = TagVarPublic (pubAddr, Expr.toVar addrExpr)
            let valueTagVar = TagVarPublic (pubAddr, Expr.toVar valueExpr)
            let tag = TagRawMemStore (inMemTagVar, addrTagVar, valueTagVar)
            fnAddTagPub outMem <| tag
          | _ -> ()
        | Jmp jmp ->
          match jmp with
          | InterCJmp (Extract (Var var, _, _), tbr, fbr) ->
            let rootVar = findRootVar cpState var
            let symOperand = toSymExpr (Var rootVar)
  #if TYPEDEBUG
            printfn "[+] Cond jmp: %A" symOperand
  #endif
            match symOperand with
            | SymCast
                (_, _,
                 SymRelOp
                   (_, RelOpType.EQ,
                    SymCast
                      (_, _,
                       SymRelOp
                         (_, RelOpType.EQ,
                          BitAnd (StorageLoad (_, Literal bv_slot),
                             Literal bv_0x1),
                          SymCast
                            (_, _,
                             SymRelOp
                               (_, RelOpType.LT, (SymVar _ as somePhiVar),
                                Literal bv_0x20)))),
                    Literal bv_0x0))
              when BitVector.isEqualToUInt64 bv_0x1 1UL
                && BitVector.isEqualToUInt64 bv_0x20 0x20UL
                && bv_0x0.IsZero
                && fnIsPhiVar (SymExpr.toVar somePhiVar) ->
              let symLocPos =
                  SymLoc.Hash [ SymLoc.Const bv_slot ] + SymLoc.PlaceHolder
              let newTagVar = TagVarSym symLocPos
              addNewTagVar newTagVar
              fnAddTag newTagVar <| TagHasType TyBytes |> ignore
            | Subtract (
                BitAnd (StorageLoad (None, Literal bv_slot), Literal bv_0x1),
                SymCast (
                  _,
                  _,
                  SymRelOp (_, RelOpType.LT, (SymVar _ as somePhiVar), Literal bv_0x20)))
              when BitVector.isEqualToUInt64 bv_0x1 1UL
                && BitVector.isEqualToUInt64 bv_0x20 0x20UL
                && fnIsPhiVar (SymExpr.toVar somePhiVar) ->
              let symLocPos = SymLoc.Hash [ SymLoc.Const bv_slot ] + SymLoc.PlaceHolder
              let newTagVar = TagVarSym symLocPos
              addNewTagVar newTagVar
              fnAddTag newTagVar <| TagHasType TyBytes |> ignore
            | CastedEquality (_, _, someSymExpr, Literal bv_0)
            | CastedEquality (_, _, Literal bv_0, someSymExpr)
                when BitVector.isEqualTo bv_0 0UL ->
              let someVar = Option.get (SymExpr.tryGetVar someSymExpr)
              fnAddTagPub someVar <| TagUsedAsHighLevJumpCond |> ignore
              match someSymExpr with
              | _ when fnIsPhiVar someVar ->
                let phiOperandVars = fnGetPhiIds someVar |> fnExpandPhiVarsToSymExprs someVar
                for phiOperVar in phiOperandVars do
                  match phiOperVar with
                  | CastedEquality (_, _, someSymExpr2, Literal bv_0_2)
                  | CastedEquality (_, _, Literal bv_0_2, someSymExpr2)
                      when BitVector.isEqualTo bv_0_2 0UL ->
                    let someVar2 = Option.get (SymExpr.tryGetVar someSymExpr2)
                    fnAddTagPub someVar2 <| TagUsedAsHighLevJumpCond |> ignore
                  | _ -> ()
              | CastedEquality (_, _, someSymExpr2, Literal bv_0_2)
              | CastedEquality (_, _, Literal bv_0_2, someSymExpr2)
                  when BitVector.isEqualTo bv_0_2 0UL ->
                let someVar2 = Option.get (SymExpr.tryGetVar someSymExpr2)
                fnAddTagPub someVar2 <| TagUsedAsHighLevJumpCond |> ignore
              | _ -> ()
            | someSymExpr ->
              let someVar = SymExpr.toVar someSymExpr
              if fnIsPhiVar someVar then
                let phiOperandVars = fnGetPhiIds someVar |> fnExpandPhiVarsToSymExprs someVar
                for phiOperVar in phiOperandVars do
                  let var = Option.get (SymExpr.tryGetVar phiOperVar)
                  fnAddTagPub var <| TagUsedAsHighLevJumpCond |> ignore
              let someVar = Option.get (SymExpr.tryGetVar someSymExpr)
              fnAddTagPub someVar <| TagUsedAsHighLevJumpCond |> ignore
            | _ -> ()
          | _ when jmp.IsInterCJmp ->
            ()
          | _ ->
            ()
          ()
        | _ -> ()
      let succs = ssa.GetSuccs v |> Array.toList
      let vs' = List.append vs' succs
      dfs recentPrivAddrs visited vs'
  dfs Set.empty Set.empty [ entryVertex ]
