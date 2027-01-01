module TypeRecTypes

open B2R2
open B2R2.BinIR
open B2R2.BinIR.SSA
open B2R2.MiddleEnd.BinGraph
open B2R2.MiddleEnd.ControlFlowGraph
open B2R2.MiddleEnd.DataFlow
open System.Collections.Generic
open System.Text.Json
open System.Text.Json.Serialization
open Prelude
open Microsoft.FSharp.Core.LanguagePrimitives

type Type =
  | TyTop
  | TyUInt of bits: int
  | TyInt of bits: int
  | TyAddr
  | TyArray of elemType: Type * length: int
  | TyBool
  | TyBytes
  | TyString
  | TyBytesN of n: int
  | TyMapping of keyType: Type * valueType: Type
  | TyStruct of Map<int, Type>
  | TyBot

with
  override this.ToString () =
    match this with
    | TyTop -> "uint256"
    | TyUInt bits -> sprintf "uint%d" bits
    | TyAddr -> "address"
    | TyArray (elemType, length) ->
      let elemTy = elemType.ToString ()
      let len = if length = 0 then "" else length.ToString ()
      $"{elemTy}[{len}]"
    | TyBool -> "bool"
    | TyBytes -> "bytes"
    | TyString -> "string"
    | TyMapping (keyType, valueType) ->
      let keyTy = keyType.ToString ()
      let valueTy = valueType.ToString ()
      $"mapping ({keyTy} => {valueTy})"
    | TyStruct fields ->
      let s =
        fields
        |> Seq.sortBy (fun (KeyValue (k, v)) -> k)
        |> Seq.map (fun (KeyValue (k, v)) -> v.ToString ())
        |> String.concat ", "
      $"({s})"
    | TyBytesN n -> $"bytes{n}"
    | TyInt b -> $"int{b}"
    | TyBot -> "nil"

[<RequireQualifiedAccess>]
type SymLoc =
  | Const of BitVector
  | PlaceHolder
  | BinOp of BinOpType * SymLoc * SymLoc
  | Hash of args: SymLoc list
  | SLoad of slot: SymLoc
  | MLoad of pubAddr: Addr * addr: SymLoc
  | CLoad of pubAddr: Addr * addr: SymLoc
  | FreeMemPtr of pubAddr: Addr * id: int
with
  static member (+) (v: SymLoc, a) =
    BinOp (BinOpType.ADD, v, a)
  static member (-) (v: SymLoc, a) =
    BinOp (BinOpType.SUB, v, a)
  static member (&&&) (v: SymLoc, a) =
    BinOp (BinOpType.AND, v, a)
  static member (/) (v: SymLoc, a) =
    BinOp (BinOpType.DIV, v, a)
  static member (*) (v: SymLoc, a) =
    BinOp (BinOpType.MUL, v, a)
  static member (!) (v: SymLoc) =
    SLoad v
  static member OfInt (n: int) =
    Const (BitVector(n, 256<rt>))

type TagVar =
  | TagVarPublic of pubAddr: Addr * var: Variable
  | TagVarPrivate of privAddr: Addr * nth: int64 * isArg: bool
  | TagVarSym of SymLoc

type PrivArgRetInfo =
  | PrivArgInfo of ProgramPoint: ProgramPoint * FunctionAddress: Addr * Offset: int64
  | PrivRetInfo of ProgramPoint: ProgramPoint * FunctionAddress: Addr * Offset: int64

type Tag =
  | TagSupertypeOf of variable: TagVar
  | TagSubtypeOf of variable: TagVar

  | TagEqualsTo of dst: TagVar

  | TagAndWithBitmask of operand: BitVector
  | TagLt of upperBound: TagVar
  | TagAddress
  | TagCalldataPtr
  | TagStoragePtr
  | TagReturn of inMem: TagVar * location: TagVar * length: TagVar
  | TagRawMemStore of inMem: TagVar * addr: TagVar * value: TagVar
  | TagFreeMemStore of freePtrRootMem: TagVar * off: TagVar option * value: TagVar
  | TagFreeMemStoreWithPhi of freePtrRootMem: TagVar * off: TagVar option * delta: TagVar * value: TagVar
  | TagCalldataCopy of freePtrRootMem: TagVar * dst: TagVar option * src: TagVar * len: TagVar
  | TagSStore of keyAddr: TagVar * value: TagVar
  | TagUsedAsOffset
  | TagUsedAsPointer
  | TagDoubleIsZero
  | TagStoredAsString
  | TagIsSigned

  | TagMemoryLoad of mem: TagVar * addr: TagVar
  | TagIsFreeMemPtr
  | TagString

  | TagArray of elemVar: TagVar * length: int

  | TagHash of memVar: TagVar * off: TagVar * len: TagVar
  | TagStorageLoad of location: TagVar
  | TagStorageStore of off: TagVar * value: TagVar

  | TagHasFreeMemStore of rootFreeMemVar: TagVar * addr: TagVar * value: TagVar

  | TagPtrBelongsTo of freePtrTagVar: TagVar
  | TagHasPtr of ptrTagVar: TagVar

  | TagCalldataLoad of location: TagVar
  | TagCalldataCopy2 of dst: TagVar* src: TagVar * len: TagVar

  | TagHasKey of var: TagVar

  | TagHasType of ty: Type

  | TagAndOp of arg1: TagVar * arg2: TagVar

  | TagUsedAsHighLevJumpCond

  | TagUsedInArithOp of op: BinOpType * nth: int

  | TagUsedAsRelOperand of op: RelOpType

  | TagUsedAsMemStoreOffset

  | TagReadValueInLoop

type PhiLoopInfo = {
  Initial: Variable
  Delta: Variable
}

type PerFuncType = {
  Addr: Addr
  Offset: Addr
  Kind: string
  Params: string list
  Returns: string list
}

module Tag =
  let getTagVars = function
    | TagStorageLoad loc -> [ loc ]
    | TagCalldataLoad loc -> [ loc ]
    | TagMemoryLoad (mem, addr) -> [ mem; addr ]
    | TagSupertypeOf var -> [ var ]
    | TagSubtypeOf var -> [ var ]
    | TagEqualsTo dst -> [ dst ]
    | TagAndWithBitmask _ -> []
    | TagLt upperBound -> [ upperBound ]
    | TagAddress -> []
    | TagCalldataPtr -> []
    | TagStoragePtr -> []
    | TagReturn (inMem, location, len) -> [ inMem; location; len ]
    | TagRawMemStore (inMem, addr, value) -> [ inMem; addr; value ]
    | TagFreeMemStore (freePtrRootMem, off, value) ->
      (Option.toList off) @ [ freePtrRootMem; value ]
    | TagFreeMemStoreWithPhi (freePtrRootMem, off, delta, value) ->
      (Option.toList off) @ [ freePtrRootMem; delta; value ]
    | TagCalldataCopy (freePtrRootMem, dst, src, len) ->
      (Option.toList dst) @ [ freePtrRootMem; src; len ]
    | TagSStore (keyAddr, value) -> [ keyAddr; value ]
    | TagUsedAsOffset -> []
    | TagUsedAsPointer -> []
    | TagDoubleIsZero -> []
    | TagStoredAsString -> []
    | TagArray (elemVar, _) -> [ elemVar ]
    | TagString -> []
    | TagHash (memVar, off, len) -> [ memVar; off; len ]
    | TagHasKey var -> [ var ]
    | TagStorageStore (off, value) -> [ off; value ]
    | TagHasType _ -> []
    | TagAndOp (arg1, arg2) -> [ arg1; arg2 ]
    | TagUsedAsHighLevJumpCond -> []
    | TagUsedInArithOp _ -> []
    | TagReadValueInLoop -> []
    | TagUsedAsRelOperand _ -> []
    | TagHasFreeMemStore (inMem, addr, value) -> [ inMem; addr; value ]
    | TagUsedAsMemStoreOffset -> []
    | TagPtrBelongsTo freePtrTagVar -> [ freePtrTagVar ]
    | TagHasPtr ptrTagVar -> [ ptrTagVar ]
    | TagCalldataCopy2 (dst, src, len) -> [ dst; src; len ]
    | TagIsFreeMemPtr -> []
    | TagIsSigned -> []

module Type =
  let rec meet t1 t2 =
    match t1, t2 with
    | _ when t1 = t2 -> t1
    | TyTop, TyStruct fields
    | TyStruct fields, TyTop when fields.Count = 1 && fields.ContainsKey 0
      ->
      fields[0]
    | TyTop, _ -> t2
    | _, TyTop -> t1
    | TyAddr, TyUInt 160
    | TyUInt 160, TyAddr -> TyAddr
    | TyBytes, TyArray _
    | TyArray _, TyBytes -> TyBytes
    | TyArray (elemType1, len1), TyArray (elemType2, len2) ->
      let elemType = meet elemType1 elemType2
      let len =
        match len1, len2 with
        | 0, l | l, 0 -> l
        | _ -> min len1 len2
      TyArray (elemType, len)
    | TyUInt 8, TyBool
    | TyBool, TyUInt 8 -> TyBool
    | TyStruct fields1, TyStruct fields2 ->
      let fields =
        fields2.Keys
        |> Seq.fold (fun (acc: Map<_,_>) k ->
          let v2 = fields2[k]
          if acc.ContainsKey k then
            let v1 = acc[k]
            let v = meet v1 v2
            acc.Add (k, v)
          else
            acc.Add (k, v2)) fields1
      TyStruct fields
    | TyStruct fields, t
    | t, TyStruct fields ->
      if fields.ContainsKey 0 && fields.Count = 1 then
        let v = fields[0]
        meet v t
      else
        let newFields =
          if fields.ContainsKey 0 then
            fields.Add (0, meet fields[0] t)
          else
            fields.Add (0, t)
        TyStruct newFields
    | TyMapping (k1, v1), TyMapping (k2, v2) ->
      TyMapping (meet k1 k2, meet v1 v2)
    | TyUInt b1, TyInt b2 ->
      TyInt <| min b1 b2
    | TyInt b1, TyUInt b2 ->
      TyInt <| min b1 b2
    | TyInt b1, TyInt b2 ->
      TyInt <| min b1 b2
    | _ -> t1

  let join t1 t2 =
    match t1, t2 with
    | _ when t1 = t2 -> t1
    | TyBot, _ -> t2
    | _, TyBot -> t1
    | TyTop, _ -> TyTop
    | _, TyTop -> TyTop
    | _ -> t1

module TagVar =
  let toVar = function
    | TagVarPublic (_, var) -> var
    | _ -> failwith "cannot convert to a variable"
