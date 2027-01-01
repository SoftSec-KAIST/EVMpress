module Engine.SolveStorage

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

let rec private convertToSymLoc symExpr =
  match symExpr with
  | Literal bv -> SymLoc.Const bv
  | HashCall (_, args) ->
    let args = SymExpr.toList args
    let args = List.map convertToSymLoc args
    SymLoc.Hash args
  | Add (symExpr1, symExpr2) ->
    let symExpr1 = convertToSymLoc symExpr1
    let symExpr2 = convertToSymLoc symExpr2
    SymLoc.BinOp (BinOpType.ADD, symExpr1, symExpr2)
  | _ -> SymLoc.PlaceHolder

let handleStorageTags (solveInfo: SolveInfo) currTagVar tag =
  match tag with
  | TagHash (inMem, off, len) ->
    match solveInfo.GetSymExpr off with
    | Literal offBv ->
      let symLen = solveInfo.GetSymExpr len
      let lenBv =
        match symLen with
        | Literal bv -> Some bv
        | Add (Literal bv, Literal bv2) -> Some <| bv + bv2
        | _ -> None
      match lenBv with
      | None -> ()
      | Some lenBv ->
        if not <| offBv.IsZero then ()
        elif BitVector.isEqualTo lenBv 0x20 then ()
        elif BitVector.isEqualTo lenBv 0x40 then
          let firstValue = solveInfo.TryLoadTagVarFromMemoryAtConstant inMem 0x00
          let secondValue = solveInfo.TryLoadTagVarFromMemoryAtConstant inMem 0x20
          match firstValue, secondValue with
          | Some keyTagVar, Some slotTagVar ->
            match SymExpr.tryToBitVector <| solveInfo.GetSymExpr slotTagVar with
            | None ->
#if TYPEDEBUG
              printfn "FIXME: non-constant slot number"
#endif
              ()
            | Some slotBv ->
              let symLoc = SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const slotBv ]
              let newTagVar = TagVarSym symLoc
              solveInfo.AddNewTagVar newTagVar
              solveInfo.AddEquality currTagVar currTagVar newTagVar
          | _ -> ()
        else ()
    | _ -> ()
  | TagStorageLoad locTagVar ->
    let symLoc = solveInfo.ExpandSymExpr locTagVar
#if TYPEDEBUG
    if true then
      printfn "[+] SLoad: %A" symLoc
#endif
    let cpState = solveInfo.GetCPStateFromTagVar locTagVar
    let funcInfo = solveInfo.GetFuncInfoFromTagVar locTagVar
    match symLoc with
    | Add (HashInputs (_, [Literal bv_slot]), (SymVar var as phiSymVar))
      when fnIsPhiVar funcInfo var
      ->
      let phiInfo = fnTryGetPhiLoopInfo funcInfo var
      match phiInfo with
      | None -> ()
      | Some phiInfo ->
        let initTagVar = mkTagVarPub (getPubAddrFromTagVar locTagVar) phiInfo.Initial
        let incTagVar = mkTagVarPub (getPubAddrFromTagVar locTagVar) phiInfo.Delta
        let initSymExpr = initTagVar |> solveInfo.ExpandSymExpr
        let incSymExpr = incTagVar |> solveInfo.ExpandSymExpr
        match initSymExpr, incSymExpr with
        | HashInputs (_, [Literal bv_slot]),
          Literal bv_inc ->
          let symLocPos = SymLoc.Hash [ SymLoc.Const bv_slot ] + SymLoc.PlaceHolder
          let symLoc = SymLoc.SLoad symLocPos
          let newTagVar = TagVarSym symLoc
          solveInfo.AddNewTagVar newTagVar
          solveInfo.AddTag currTagVar newTagVar <| TagReadValueInLoop
          solveInfo.AddEquality currTagVar currTagVar newTagVar
        | _ -> ()
      ()
    | _ when fnIsPhiVar funcInfo (SymExpr.toVar symLoc) ->
      let var = SymExpr.toVar symLoc
      let phiInfo = fnTryGetPhiLoopInfo funcInfo var
      match phiInfo with
      | None -> ()
      | Some phiInfo ->
        let initTagVar = mkTagVarPub (getPubAddrFromTagVar locTagVar) phiInfo.Initial
        let incTagVar = mkTagVarPub (getPubAddrFromTagVar locTagVar) phiInfo.Delta
        let initSymExpr = initTagVar |> solveInfo.ExpandSymExpr
        let incSymExpr = incTagVar |> solveInfo.ExpandSymExpr
        match initSymExpr, incSymExpr with
        | HashInputs (_, [Literal bv_slot]),
          Literal bv_inc ->
          let symLocPos =
            SymLoc.Hash [ SymLoc.Const bv_slot ]
            + SymLoc.PlaceHolder
          let symLoc = SymLoc.SLoad symLocPos
          let newTagVar = TagVarSym symLoc
          solveInfo.AddNewTagVar newTagVar
          solveInfo.AddTag currTagVar newTagVar <| TagReadValueInLoop
          solveInfo.AddEquality currTagVar currTagVar newTagVar
        | _ -> ()
        ()
    | Literal bv_slot ->
      let symLoc = SymLoc.SLoad (SymLoc.Const bv_slot)
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      solveInfo.AddEquality currTagVar currTagVar newTagVar
    | Add (
        Divide (Literal bv_idx, Literal bv_perSlotFields),
        HashInputs (_, [Literal bv_slot])) ->
      let symLoc =
        SymLoc.SLoad <| SymLoc.BinOp (BinOpType.ADD, SymLoc.Hash [ SymLoc.Const bv_slot ], SymLoc.PlaceHolder)
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      solveInfo.AddEquality currTagVar currTagVar newTagVar
    | Add (HashCall (_, args), symIdx) ->
      let symLoc = convertToSymLoc symLoc
      match symLoc with
      | SymLoc.BinOp (BinOpType.ADD, SymLoc.Hash [ key; loc ], SymLoc.Const _) ->
        let tagVarVal = TagVarSym <| SymLoc.SLoad symLoc
        solveInfo.AddNewTagVar tagVarVal
        solveInfo.AddEquality currTagVar currTagVar tagVarVal
      | _ -> ()
    | HashCall (_, args) ->
      let args = SymExpr.toList args
      match args with
      | [ symKey; symSlot ] when symSlot.IsSymNum ->
        let slotBv = SymExpr.toBitVector symSlot
        let symLocLoc = SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const slotBv ]
        let symLocVal = SymLoc.SLoad symLocLoc
        let newTagVar = TagVarSym symLocVal
        solveInfo.AddNewTagVar newTagVar
        solveInfo.AddEquality currTagVar currTagVar newTagVar
        let keyVar = SymExpr.toVar symKey
        let pubAddr = getPubAddrFromTagVar locTagVar
        let keyTagVar = mkTagVarPub pubAddr keyVar
        solveInfo.AddTag currTagVar newTagVar <| TagHasKey keyTagVar
      | [ symKey; HashCall (Some firstSHA3Var, args') ] ->
        let args' = SymExpr.toList args'
        match args' with
        | [ symKey'; symSlot ] when symSlot.IsSymNum ->
          let slotBv = SymExpr.toBitVector symSlot
          let symLoc = SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const slotBv ]
          let newTagVar = TagVarSym symLoc
          solveInfo.AddNewTagVar newTagVar
          let firstSHA3TagVar = mkTagVarPub (getPubAddrFromTagVar locTagVar) firstSHA3Var
          solveInfo.AddEquality currTagVar firstSHA3TagVar newTagVar
          solveInfo.AddTag currTagVar newTagVar <| TagHasKey (mkTagVarPub (getPubAddrFromTagVar locTagVar) (SymExpr.toVar symKey'))
          let secondBaseSymLoc = SymLoc.Hash [ SymLoc.PlaceHolder; symLoc ]
          let secondBaseTagVar = TagVarSym secondBaseSymLoc
          solveInfo.AddTag currTagVar secondBaseTagVar <| TagHasKey (mkTagVarPub (getPubAddrFromTagVar locTagVar) (SymExpr.toVar symKey))
          let symLoc = SymLoc.SLoad secondBaseSymLoc
          let newTagVar = TagVarSym symLoc
          solveInfo.AddNewTagVar newTagVar
          solveInfo.AddEquality currTagVar currTagVar newTagVar
        | _ -> ()
      | _ -> ()
    | _ -> ()
  | TagStorageStore (off, value) ->
    let symOff = solveInfo.ExpandSymExpr off
    let symValue = solveInfo.ExpandSymExpr value
#if TYPEDEBUG
    if true then
      let offStr = SymExpr.toString symOff
      let valueStr = SymExpr.toString symValue
      printfn "[+] SStore: %A |-> %A" symOff symValue
      printfn "[+] SStore: %s |-> %s" offStr valueStr
#endif
    match symOff with
    | Literal bvSlot ->
      let symLoc = SymLoc.SLoad (SymLoc.Const bvSlot)
      let newTagVar = TagVarSym symLoc
      let valueVar = SymExpr.toVar symValue
      let valueTagVar = mkTagVarPub (getPubAddrFromTagVar value) valueVar
      solveInfo.AddNewTagVar newTagVar
      solveInfo.AddEquality currTagVar newTagVar valueTagVar
    | HashCall (_, args) ->
      let args = SymExpr.toList args
      match args with
      | [ symKey; symSlot ] when symSlot.IsSymNum ->
        let slotBv = SymExpr.toBitVector symSlot
        let symLoc = SymLoc.SLoad <| SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const slotBv ]
        let newTagVar = TagVarSym symLoc
        solveInfo.AddNewTagVar newTagVar
        let srcValueVar = SymExpr.toVar symValue
        let srcValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) srcValueVar
        solveInfo.AddEquality currTagVar newTagVar srcValueTagVar
        let keyVar = SymExpr.toVar symKey
        let pubAddr = getPubAddrFromTagVar off
        let keyTagVar = mkTagVarPub pubAddr keyVar
        solveInfo.AddTag currTagVar newTagVar <| TagHasKey keyTagVar
      | _ -> ()
    | Add (Literal bv_sha3, StorageLoad (_, Literal bv_slot))
      when BitVector.calculateKeccak256 bv_slot = bv_sha3 ->
      let symLocBase = SymLoc.BinOp (BinOpType.ADD, SymLoc.Hash [ SymLoc.Const bv_slot ], SymLoc.PlaceHolder)
      let newTagVar = TagVarSym symLocBase
      solveInfo.AddNewTagVar newTagVar
      let ty = TyArray (TyTop, 0)
      solveInfo.AddTag currTagVar newTagVar <| TagHasType ty
      let elemTagVar = TagVarSym (SymLoc.SLoad symLocBase)
      solveInfo.AddNewTagVar elemTagVar
      match symValue with
      | BitOr (
          Add (lengthExpr1, lengthExpr2),
          BitAnd (
            SymBinOp (_, BinOpType.APP, SymFuncName "msg.data",
              SymExprList (_, [Add (Literal bv_0x20,
                Add (Literal bv_0x4, CalldataLoad (SymExprList (_, [bv_0x4_2]))))])),
            BitNot (Literal bv_0xff)))
        when lengthExpr1 = lengthExpr2 ->
        solveInfo.AddTag currTagVar elemTagVar <| TagHasType TyBytes
      | _ ->
        ()
      let symLoc = SymLoc.SLoad symLocBase
      let newTagVar = TagVarSym symLoc
      let valueVar = SymExpr.toVar symValue
      let valueTagVar = mkTagVarPub (getPubAddrFromTagVar value) valueVar
      solveInfo.AddNewTagVar newTagVar
      solveInfo.AddEquality currTagVar valueTagVar newTagVar
    | Add (HashInputs (_, [keySymExpr; Literal bv_slot]), Literal bv_fieldOffset) ->
#if TYPEDEBUG
      printfn "[+] mapping-struct field: %A %A" bv_slot bv_fieldOffset
#endif
      let symLoc = SymLoc.SLoad (SymLoc.BinOp (BinOpType.ADD, SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const bv_slot ], SymLoc.Const bv_fieldOffset))
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let valueVar = SymExpr.toVar symValue
      let valueTagVar = mkTagVarPub (getPubAddrFromTagVar value) valueVar
      solveInfo.AddEquality currTagVar valueTagVar newTagVar
    | _ -> ()
    match symValue with
    | BitOr (
        BitAnd (
          BitNot (Multiply (Literal fieldMask, Power (None, Literal bv_0x100, Literal bv_0x0))),
          StorageLoad (
            None,
            Add (
              Literal bv_structFieldOff,
              HashInputs (None, [someFirstKey; Literal bv_slot])))),
        Multiply (
          someValue,
          SymBinOp (
            _,
            _,
            SymFuncName "exp",
            SymExprList (_, [Literal bv_0x100_2; Literal bv_0x0_2])))) ->
      let symLocBase =
        SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const bv_slot ]
      let symLocBaseTagVar = TagVarSym symLocBase
      solveInfo.AddNewTagVar symLocBaseTagVar
      let firstKeyVar = SymExpr.toVar someFirstKey
      let firstKeyTagVar = mkTagVarPub (getPubAddrFromTagVar off) firstKeyVar
      let tagHasKey = TagHasKey firstKeyTagVar
      solveInfo.AddTag currTagVar symLocBaseTagVar tagHasKey
      let symLoc =
        SymLoc.BinOp (
          BinOpType.AND,
          SymLoc.SLoad <| symLocBase + SymLoc.Const bv_structFieldOff,
          SymLoc.Const <| BitVector.Exp (bv_0x100_2, bv_0x0_2)
        )
      let symLocTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar symLocTagVar
      let valueVar = SymExpr.toVar someValue
      let valueTagVar = mkTagVarPub (getPubAddrFromTagVar value) valueVar
      solveInfo.AddEquality currTagVar symLocTagVar valueTagVar
    | BitOr (
        Multiply (ShiftLeft (Literal bv_0x1, Literal bv_0xa8), someValue),
        BitAnd (
          StorageLoad (_, Literal bv_slot),
          BitNot (ShiftLeft (Literal bv_0xff, Literal bv_0xa8_1))))
      when bv_0x1.IsOne
        && BitVector.isBitmask bv_0xff
        && bv_0xa8 = bv_0xa8_1
      ->
      let absoluteMask = bv_0xff * BitVector.Shl(bv_0x1, bv_0xa8)
      let symLoc =
        SymLoc.BinOp (
          BinOpType.AND,
          SymLoc.SLoad (SymLoc.Const bv_slot),
          SymLoc.Const absoluteMask
        )
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let someValueVar = SymExpr.toVar someValue
      let someValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) someValueVar
      solveInfo.AddEquality currTagVar newTagVar someValueTagVar
    | BitOr (
        BitAnd (Literal bv_otherBitmask, StorageLoad (_, Literal bv_slot)),
        BitAnd (Literal bv_lenBitmask, someValue))
      when bv_lenBitmask |> BitVector.isBitmask
        && BitVector.Not bv_otherBitmask = bv_lenBitmask
      ->
      let symLoc = SymLoc.SLoad (SymLoc.Const bv_slot)
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let someValueVar = SymExpr.toVar someValue
      let someValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) someValueVar
      solveInfo.AddEquality currTagVar newTagVar someValueTagVar
    | BitOr (
        BitAnd (
          BitNot (Multiply (Literal bv_0xff, Power (_, Literal bv_0x100, Literal bv_0x0))),
          StorageLoad (_, HashInputs (_, [someKey; Literal bv_slot]))),
        Multiply (someValue, Power (_, Literal bv_0x100_1, Literal bv_0x0_1))) ->
      let absoluteMask = bv_0xff * BitVector.Exp (bv_0x100, bv_0x0)
      let symLoc =
        SymLoc.BinOp (BinOpType.AND,
          SymLoc.SLoad (SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const bv_slot ]),
          SymLoc.Const absoluteMask
        )
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let someValueVar = SymExpr.toVar someValue
      let someValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) someValueVar
      solveInfo.AddEquality currTagVar newTagVar someValueTagVar
    | BitOr (
        BitAnd (
          BitNot (Multiply (Literal bv_0xff, Power (_, Literal bv_0x100, Literal bv_0x14))),
          StorageLoad (None, Literal bv_slot)),
        Multiply (someValue, Power (_, Literal bv_0x100_2, Literal bv_0x14_2)))
      when BitVector.isBitmask bv_0xff
        && BitVector.isEqualTo bv_0x100 0x100
        && BitVector.isEqualTo bv_0x100_2 0x100
        && bv_0x14 = bv_0x14_2 ->
      let absoluteMask = bv_0xff * BitVector.Exp (bv_0x100, bv_0x14)
      let symLoc = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const bv_slot), SymLoc.Const absoluteMask)
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let someValueVar = SymExpr.toVar someValue
      let someValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) someValueVar
      solveInfo.AddEquality currTagVar newTagVar someValueTagVar
    | BitOr (
        Multiply (
          Literal bv_0x10000,
          SymCast (
            _,
            CastKind.ZeroExt,
            SymRelOp (
              _,
              RelOpType.EQ,
              CastedEquality (CastKind.ZeroExt, _, some_value, Literal bv_0x0),
              Literal bv_0x0_2))),
        BitAnd (StorageLoad (_, Literal bv_slot), BitNot (Literal bv_0xff0000)))
        when bv_0x0.IsZero && bv_0x0_2.IsZero ->
      let symLoc = SymLoc.BinOp (BinOpType.AND,
                                 SymLoc.SLoad (SymLoc.Const bv_slot),
                                 SymLoc.Const bv_0xff0000)
      let newTagVar = TagVarSym symLoc
      let someValueVar = SymExpr.toVar some_value
      let someValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) someValueVar
      solveInfo.AddNewTagVar newTagVar
      solveInfo.AddEquality currTagVar newTagVar someValueTagVar
      solveInfo.AddTag currTagVar newTagVar <| TagHasType TyBool
    | BitOr (
        Multiply (Literal bv_0x100000000, BitAnd (srcValue, Literal bv_0xffffffff)),
        BitAnd (BitNot (Literal bv_0xffffffff00000000), StorageLoad (None, Literal bv_slot)))
        when BitVector.isBitmask bv_0xffffffff
          && bv_0xffffffff * bv_0x100000000 = bv_0xffffffff00000000 ->
      let symLoc = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const bv_slot), SymLoc.Const bv_0xffffffff00000000)
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let srcValueVar = SymExpr.toVar srcValue
      let srcValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) srcValueVar
      solveInfo.AddEquality currTagVar newTagVar srcValueTagVar
    | BitOr (
        BitAnd (
          BitNot (Literal bv_0xff),
          StorageLoad (_, HashInputs (_, [someKeySymExpr; Literal bv_slot]))),
        someValueSymExpr)
      when BitVector.isBitmask bv_0xff ->
      let symLoc =
        SymLoc.BinOp (BinOpType.AND,
          SymLoc.SLoad (SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const bv_slot ]),
          SymLoc.Const bv_0xff)
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let keyVar = SymExpr.toVar someKeySymExpr
      let keyTagVar = mkTagVarPub (getPubAddrFromTagVar value) keyVar
      let valueVar = SymExpr.toVar someValueSymExpr
      let valueTagVar = mkTagVarPub (getPubAddrFromTagVar value) valueVar
      solveInfo.AddEquality currTagVar newTagVar valueTagVar
    | BitOr (
        BitAnd (
          BitNot (Subtract (ShiftLeft (Literal bv_0x1, Literal bv_0xa0), Literal bv_0x1_2)),
          StorageLoad (
            _,
            Add (
              Literal slotHash,
              SymBinOp (_, _, SymFuncName "sload", SymExprList (_, [Literal bv_slot]))))),
        someValue)
      when bv_0x1.IsOne
        && bv_0x1_2.IsOne
        && BitVector.isMultipleOfUInt64 bv_0xa0 8UL
        && BitVector.calculateKeccak256 bv_slot = slotHash
      ->
      let symLocPtr = SymLoc.BinOp (BinOpType.ADD, SymLoc.Hash [ SymLoc.Const bv_slot ], SymLoc.PlaceHolder)
      let newTagVar = TagVarSym symLocPtr
      solveInfo.AddNewTagVar newTagVar
      solveInfo.AddTag currTagVar newTagVar <| TagHasType (TyArray (TyTop, 0))
      let absoluteMask = BitVector.Shl(bv_0x1, bv_0xa0) - bv_0x1_2
      let symLoc = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad symLocPtr, SymLoc.Const absoluteMask)
      let newTagVar = TagVarSym symLoc
      solveInfo.AddNewTagVar newTagVar
      let someValueVar = SymExpr.toVar someValue
      let someValueTagVar = mkTagVarPub (getPubAddrFromTagVar value) someValueVar
      solveInfo.AddEquality currTagVar newTagVar someValueTagVar
    | _ -> ()
  | TagHasKey keyTagVar ->
    for tag in solveInfo.GetTagsFromTagVar currTagVar do
      match tag with
      | TagHasKey keyTagVar' when keyTagVar <> keyTagVar' ->
        solveInfo.AddEquality currTagVar keyTagVar keyTagVar'
      | _ -> ()
  | TagAndOp (tagVar1, tagVar2) ->
    let fn tagVar1 tagVar2=
      let symExpr1 = solveInfo.ExpandSymExpr tagVar1
      let symExpr2 = solveInfo.ExpandSymExpr tagVar2

      let fnTryGetBitmaskBitsFromSymExpr symExpr =
        match symExpr with
        | Literal bv when BitVector.isBitmask bv ->
          BitVector.getBitmaskBits bv
          |> Some
        | Subtract (ShiftLeft (Literal bv_0x1, Literal bv_a0), Literal bv_1)
          when bv_1.IsOne
            && bv_0x1.IsOne
            && BitVector.isMultipleOfUInt64 bv_a0 8UL ->
          BitVector.Shl(bv_0x1, bv_a0) - bv_1
          |> BitVector.getBitmaskBits
          |> Some
        | _ -> None

      match symExpr1, symExpr2 with
      | Literal bv_0xff,
         Divide (StorageLoad (_, Literal bv_slot),
            ShiftLeft (Literal bv_0x1,
               Literal bv_0xa0))
       | Divide (
           StorageLoad (_, Literal bv_slot),
           ShiftLeft (Literal bv_0x1, Literal bv_0xa0)),
         Literal bv_0xff
        when BitVector.isBitmask bv_0xff
          && bv_0x1.IsOne
          && BitVector.isMultipleOfUInt64 bv_0xa0 8UL ->
        let absoluteBitmask = BitVector.Shl(bv_0x1, bv_0xa0)
        let symLoc = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const bv_slot), SymLoc.Const absoluteBitmask)
        let newTagVar = TagVarSym symLoc
        solveInfo.AddNewTagVar newTagVar
        solveInfo.AddEquality currTagVar currTagVar newTagVar
        solveInfo.AddTag currTagVar newTagVar <| TagHasType (TyUInt <| BitVector.getBitmaskBits bv_0xff)
      | Divide (
          StorageLoad (None, Literal bv_slot),
          Literal bv_0x10000000000000000000000000000000000000000),
        Literal bv_0xff
        when BitVector.isEqualTo bv_0xff 0xff
          && (bv_0x10000000000000000000000000000000000000000 - 1UL) |> BitVector.isBitmask ->
        let absoluteBitmask = bv_0x10000000000000000000000000000000000000000 * bv_0xff
        let symLoc = SymLoc.BinOp (BinOpType.AND, SymLoc.SLoad (SymLoc.Const bv_slot), SymLoc.Const absoluteBitmask)
        let newTagVar = TagVarSym symLoc
        solveInfo.AddNewTagVar newTagVar
        solveInfo.AddEquality currTagVar currTagVar newTagVar
      | Divide (StorageLoad (None, someLocSymExpr), someDivisor),
        Literal bv_0xff
        when BitVector.isBitmask bv_0xff
          && SymExpr.constantFolding someDivisor
             |> (fun e -> match e with | Literal bv -> bv.IsOne || bv - 1UL |> BitVector.isBitmask | _ -> false)
        ->
        match tagVar1 with
        | TagVarPublic (pubAddr, _)
          when solveInfo.ConvertToStorageSymLoc pubAddr someLocSymExpr <> SymLoc.PlaceHolder
          ->
          let innerSymLoc = solveInfo.ConvertToStorageSymLoc pubAddr someLocSymExpr
          let posBitmask = SymExpr.constantFolding someDivisor |> SymExpr.toBitVector
          let symLoc = SymLoc.SLoad innerSymLoc &&& SymLoc.Const posBitmask
          let newTagVar = TagVarSym symLoc
          solveInfo.AddNewTagVar newTagVar
          solveInfo.AddTag currTagVar newTagVar <| TagHasType (TyUInt <| BitVector.getBitmaskBits bv_0xff)
          solveInfo.AddEquality currTagVar currTagVar newTagVar
        | _ -> ()
      | StorageLoad (_, HashCall (_, args)),
        lengthBitmask
        ->
        let args = SymExpr.toList args
        match args with
        | [ _; Literal bv_slot] ->
          let symLoc = SymLoc.SLoad (SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const bv_slot ])
          let newTagVar = TagVarSym symLoc
          solveInfo.AddNewTagVar newTagVar
          solveInfo.AddEquality currTagVar currTagVar newTagVar
          let bits = fnTryGetBitmaskBitsFromSymExpr lengthBitmask
          match bits with
          | Some bits ->
            solveInfo.AddTag currTagVar newTagVar <| TagHasType (TyUInt bits)
          | _ -> ()
        | _ -> ()
      | Divide (StorageLoad (_, HashCall (_, args)), divisor),
        lengthBitmask
        ->
        let args = SymExpr.toList args
        match args with
        | [ _; Literal bv_slot] ->
          let addMaskedLoad mask =
            let key = SymLoc.Hash [ SymLoc.PlaceHolder; SymLoc.Const bv_slot ]
            let load = SymLoc.SLoad key
            let masked = SymLoc.BinOp (BinOpType.AND, load, SymLoc.Const mask)
            let tag = TagVarSym masked
            solveInfo.AddNewTagVar tag
            solveInfo.AddEquality currTagVar currTagVar tag
            match fnTryGetBitmaskBitsFromSymExpr lengthBitmask with
            | Some bits -> solveInfo.AddTag currTagVar tag (TagHasType (TyUInt bits))
            | None -> ()
          match divisor with
          | Literal mask -> addMaskedLoad mask
          | ShiftLeft (Literal n, Literal shift) ->
            addMaskedLoad (BitVector.Shl(n, shift))

          | _ -> ()
        | _ -> ()
      | SymBinOp (_, BinOpType.APP, SymFuncName "msg.data", args),
        Literal bv
        when BitVector.isBytesNBitmask bv ->
        let n = BitVector.getBytesNBitmaskBytes bv
        let tagHasType = TagHasType (TyBytesN n)
        solveInfo.AddTag currTagVar currTagVar tagHasType |> ignore
      | _ -> ()

      let tryGetSymLoc tagVar =
        match solveInfo.PerVarTags.TryGetValue tagVar with
        | false, _ -> None
        | true, tags ->
          tags |> Seq.tryPick (function
            | TagEqualsTo ( TagVarSym symLoc )-> Some symLoc
            | _ -> None)
      let symLoc1 = tryGetSymLoc tagVar1
      match symLoc1, symExpr2 with
      | Some (SymLoc.SLoad _ as symLoc1),
        Literal bv_bitmask
          when BitVector.isBitmask bv_bitmask ->
        let newSymLoc = SymLoc.BinOp (BinOpType.AND, symLoc1, SymLoc.Const bv_bitmask)
        let newTagVar = TagVarSym newSymLoc
        solveInfo.AddNewTagVar newTagVar
        solveInfo.AddEquality currTagVar currTagVar newTagVar
      | _ -> ()
    fn tagVar1 tagVar2
    fn tagVar2 tagVar1

  | _ -> ()
