namespace EVMpress.Type

open System
open System.Collections.Generic
open System.Collections.Concurrent
open System.Threading.Tasks.Dataflow
open B2R2
open B2R2.FrontEnd
open B2R2.MiddleEnd.BinGraph
open B2R2.MiddleEnd.SSA
open B2R2.MiddleEnd.ControlFlowGraph
open B2R2.MiddleEnd.ControlFlowAnalysis.Strategies
open B2R2.MiddleEnd.DataFlow
open B2R2.BinIR
open B2R2.BinIR.SSA
open B2R2.MiddleEnd.ControlFlowAnalysis

type FakeCPState = {
  SSAEdges: SSAEdges
}

[<AutoOpen>]
module private DataFlowManagerLogics =
  let addInOutMemVars inVars outVars =
    let inVar = { Kind = MemVar; Identifier = -1 }
    let outVar = { Kind = MemVar; Identifier = -1 }
    inVar :: inVars, outVar :: outVars

type DataFlowManager (hdl: BinHandle) =
  let usesMulticore = false

  let cache = Dictionary ()

  let stream = BufferBlock ()

  let evmStmtProcessor =
    { new IStmtPostProcessor with
        member _.WordSize with get () = WordSize.Bit256
        member _.PostProcess stmt =
          match stmt with
          | Def (outMemVar, Store (inMemVar, rt1, addr,
                                   BinOp (BinOpType.APP, rt2, FuncName fname,
                                          ExprList args)))
            when fname = "mload"
              || fname = "keccak256" ->
            let dstExpr =
              let inMemVar = { Kind = MemVar; Identifier = -1 }
              let inMem = Var inMemVar
              let newArgs = inMem :: args
              let argsWithInMem = ExprList newArgs
              BinOp (BinOpType.APP, rt2, FuncName fname, argsWithInMem)
            Def (outMemVar, Store (inMemVar, rt1, addr, dstExpr))
          | ExternalCall ((BinOp (BinOpType.APP, _, FuncName fname, _)) as e,
                          _, _)
            when fname = "calldatacopy"
              || fname = "mstore"
              || fname = "mstore8"
              || fname = "return"
              || fname = "sstore" ->
            let inVars, outVars = addInOutMemVars [] []
            ExternalCall (e, inVars, outVars)
          | stmt -> stmt }

  let ssaFactory = SSALifterFactory.Create (hdl, evmStmtProcessor)

  let fn g ep =
    let ssa = ssaFactory.Lift g
    let ssaEdges = SSAEdges(ssa)
    let cpState = { SSAEdges = ssaEdges }
    let info =
      { EntryPoint = ep
        OriginalCFG = g
        CPState = cpState
        SSACFG = ssa
        SymExprMemo = Dictionary ()
        RootMemMemo = Dictionary () }
    cache[ep] <- info

  let makeWorker () = task {
    while true do
      let! (ep, g) = stream.ReceiveAsync ()
      fn g ep
    }

  let workerNums =
    Environment.ProcessorCount / 2
    |> max 1

  let _workers =
    if not usesMulticore then Array.empty
    else Array.init workerNums (fun _ -> makeWorker ())

  member _.RegisterCFG addr g =
    if usesMulticore then
      stream.Post (addr, g) |> ignore
    else
      fn g addr

  member this.GetDataFlowInfo addr =

    if not <| cache.ContainsKey addr then
      failwith ""
      this.GetDataFlowInfo addr
    else
      cache[addr]

  member this.GetDataFlowInfo(g, addr) =

    if not <| cache.ContainsKey addr then
      fn g addr
      cache[addr]
    else
      cache[addr]

and PerFuncDataFlowInfo = {
  EntryPoint: Addr
  OriginalCFG: IDiGraph<LowUIRBasicBlock, CFGEdgeKind>
  SSACFG: IDiGraph<SSABasicBlock, CFGEdgeKind>
  CPState: FakeCPState
  SymExprMemo: Dictionary<SSA.Variable, SymExpr>
  RootMemMemo: Dictionary<int, SSA.Variable option>
}

and SymExpr =
  | SymVar of SSA.Variable
  | SymNum of SSA.Variable option * BitVector
  | SymBinOp of SSA.Variable option * BinOpType * SymExpr * SymExpr
  | SymRelOp of SSA.Variable option * RelOpType * SymExpr * SymExpr
  | SymUnOp of SSA.Variable option * UnOpType * SymExpr
  | SymCast of SSA.Variable option * CastKind * SymExpr
  | SymLoad of SSA.Variable option * memVar: SSA.Variable * addr: SymExpr
  | SymStore of SSA.Variable option * memVar: SSA.Variable * addr: SymExpr * value: SymExpr
  | SymExtract of SSA.Variable option * SymExpr
  | SymIte of SSA.Variable option * SymExpr * SymExpr * SymExpr
  | SymFuncName of string
  | SymExprList of SSA.Variable option * SymExpr list
  | SymUndefined of SSA.Variable option * string
  | SymNil
