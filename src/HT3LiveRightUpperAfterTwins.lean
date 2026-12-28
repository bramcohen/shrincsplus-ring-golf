import HT3LiveRightStoredUpper
import HT3LiveRightExitUpper

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, every word at or above 0x4bbcd8 is as it was before the
entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.upper_after_twins {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    ∀ p : Word, 0x4bbcd8 ≤ p.toNat → x.getMem p = s.getMem p := by
  intro p hp
  exact (e.exit_upper out p hp).trans (e.stored_upper p hp)

#print axioms RightEntry.upper_after_twins
end Alias29.U2752.HT3.Launch
