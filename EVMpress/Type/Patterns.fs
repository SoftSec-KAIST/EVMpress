module Engine.Patterns

open B2R2.BinIR
open EVMpress.Type

[<return: Struct>]
let (|Literal|_|) = function
  | SymNum (_, n) -> ValueSome n
  | _ -> ValueNone

[<return: Struct>]
let (|BitNot|_|) = function
  | SymUnOp (_, UnOpType.NOT, operand) -> ValueSome operand
  | _ -> ValueNone

[<return: Struct>]
let (|Add|_|) = function
  | SymBinOp (_, BinOpType.ADD, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|Subtract|_|) = function
  | SymBinOp (_, BinOpType.SUB, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|Multiply|_|) = function
  | SymBinOp (_, BinOpType.MUL, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|Divide|_|) = function
  | SymBinOp (_, BinOpType.DIV, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|ShiftLeft|_|) = function
  | SymBinOp (_, BinOpType.SHL, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|ShiftRight|_|) = function
  | SymBinOp (_, BinOpType.SHR, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|BitAnd|_|) = function
  | SymBinOp (_, BinOpType.AND, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|BitOr|_|) = function
  | SymBinOp (_, BinOpType.OR, x, y) -> ValueSome (x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|StorageLoad|_|) = function
  | SymBinOp (_, BinOpType.APP, SymFuncName "sload", SymExprList (origin, [slot])) ->
    ValueSome (origin, slot)
  | _ -> ValueNone

[<return: Struct>]
let (|HashInputs|_|) = function
  | SymBinOp (_, BinOpType.APP, SymFuncName "sha3", SymExprList (origin, inputs)) ->
    ValueSome (origin, inputs)
  | _ -> ValueNone

[<return: Struct>]
let (|Power|_|) = function
  | SymBinOp (_, BinOpType.APP, SymFuncName "exp", SymExprList (origin, [x; y])) ->
    ValueSome (origin, x, y)
  | _ -> ValueNone

[<return: Struct>]
let (|MemoryLoad|_|) = function
  | SymBinOp (_, BinOpType.APP, SymFuncName "mload", args) -> ValueSome args
  | _ -> ValueNone

[<return: Struct>]
let (|CalldataLoad|_|) = function
  | SymBinOp (_, _, SymFuncName "msg.data", args) -> ValueSome args
  | _ -> ValueNone

[<return: Struct>]
let (|CalldataSize|_|) = function
  | SymBinOp (_, _, SymFuncName "msg.data.size", _) -> ValueSome ()
  | _ -> ValueNone

[<return: Struct>]
let (|HashCall|_|) = function
  | SymBinOp (origin, BinOpType.APP, SymFuncName "sha3", args) -> ValueSome (origin, args)
  | _ -> ValueNone

[<return: Struct>]
let (|CastedEquality|_|) = function
  | SymCast (_, kind, SymRelOp (origin, RelOpType.EQ, x, y)) -> ValueSome (kind, origin, x, y)
  | _ -> ValueNone
