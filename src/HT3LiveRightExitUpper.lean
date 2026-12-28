import HT3LiveTwinExitKeep
import HT3LaunchRightStore2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, every word at or above 0x4bbcd8 is as it was before the
scan. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_upper {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    ∀ p : Word, 0x4bbcd8 ≤ p.toNat → x.getMem p = u.getMem p := by
  intro p hp
  apply out.keep_other p
  · rw [e.frame]
    rintro rfl
    exact absurd hp (by decide)
  · rw [e.slot]
    rintro rfl
    exact absurd hp (by decide)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero _)

#print axioms RightEntry.exit_upper
end Alias29.U2752.HT3.Launch
