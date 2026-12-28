import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

The third return keeps the stack and persistent registers as before the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.stack_regs {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) :
    ∀ i ∈ Reg.x2 :: FirstEntry.persistent, w.getReg i = v.getReg i := by
  intro i hi
  simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact (b.regs _ (by decide)).trans (e.regs _ (by decide))

#print axioms ThirdReturn.stack_regs
end Alias29.U2752.HT3.Launch
