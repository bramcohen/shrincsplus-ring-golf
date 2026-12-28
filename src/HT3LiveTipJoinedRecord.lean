import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

A complete tip record of the first draw, with modulus one, is a joined record with zero children and modulus
one at the same state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {t : MachineState} {d : Word} {a : BitVec 256}

theorem TipRecord.to_joined (r : TipRecord t d a) : JoinedRecord t d 0 0 a 1 := by
  refine ⟨r.lo,r.hi,?_,?_,?_,r.twin⟩
  · rw [r.left]; rfl
  · rw [r.right]; rfl
  · rw [Nat.mod_one]; exact r.label

#print axioms TipRecord.to_joined
end Alias29.U2752.HT3.Launch
