import LeafAllCallStack
import HT3ParentStack

/-! Statement and proofs; built by the lead before landing.

After the control area call, the leaf return, the record store and the first parent the stack pointer is the starting one. -/
namespace Alias29.U2752.HT3.FirstEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Parent.call_stack {h : Hash} {seed : BitVec 128} {s v t u w : MachineState}
    {a : BitVec 256} (call : TopCall.Leaves 0x5808 s v) (leaves : LeafAll.Returned .sign h seed v t)
    (record : Stored t u a) (parent : Parent u w) : w.getReg .x2 = s.getReg .x2 :=
  (Parent.stack_start record parent).trans (LeafAll.call_stack call leaves)

#print axioms Parent.call_stack
end Alias29.U2752.HT3.FirstEntry
