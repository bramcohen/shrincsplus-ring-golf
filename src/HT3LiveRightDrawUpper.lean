import HT3LiveRightUpperAfterTwins
import HT3LaunchPartner2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan of a right entry and a kept seek step, every word at or above 0x4bbcd8 is as it was
before the entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
open LeafMark (Mode)

theorem RightEntry.draw_upper {m : Mode} {s u x v : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x v) :
    ∀ p : Word, 0x4bbcd8 ≤ p.toNat → v.getMem p = s.getMem p := by
  intro p hp
  have same : v.getMem p = x.getMem p := by
    first
    | exact congrFun kept.mem p
    | (rw [MachineState.getMem, MachineState.getMem, kept.mem])
  exact same.trans (e.upper_after_twins out p hp)

#print axioms RightEntry.draw_upper
end Alias29.U2752.HT3.Launch
