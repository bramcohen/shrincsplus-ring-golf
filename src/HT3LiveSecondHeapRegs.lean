import HT3LiveSecondReturnRegs
import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the stack and persistent registers are as
before the fourth seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.heap_regs {m : Mode} {h : Hash} {s v t u : MachineState} {k : Nat} {base : Word}
    {a : BitVec 256} (f : FourthSeek m h s v k) (b : SecondPair m h s v t)
    (out : Matched.Inserted base t u a 0 1) :
    ∀ i ∈ Reg.x2 :: FirstEntry.persistent, u.getReg i = s.getReg i := by
  intro i hi
  refine (b.inserted_regs out i hi).trans ?_
  rcases List.mem_cons.mp hi with rfl | rest
  · exact f.stack
  · exact f.regs i rest

#print axioms SecondPair.heap_regs
end Alias29.U2752.HT3.Launch
