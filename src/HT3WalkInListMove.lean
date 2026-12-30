import SignLogHT3WalkRecords2752

/-! Statement and proofs; built by the lead before landing.

A record of a frame's current list stays one when only the registers change and the memory is the same. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem InList.move {s t : MachineState} {j : Nat} {p q : Word} (mem : t.mem = s.mem) (same : q = p)
    (h : InList s j p) : InList t j q := by
  subst same
  have g (a : Word) : t.getMem a = s.getMem a := by simp only [MachineState.getMem, mem]
  simp only [InList, listStart, listEnd, g]
  exact h

#print axioms InList.move
end Alias29.U2752.SignerLog.HT3Walk
