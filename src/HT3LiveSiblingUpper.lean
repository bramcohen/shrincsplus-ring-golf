import HT3LaunchSibling2752
import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 keeps every word at or above 0x4bbcd8 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.keep_above_first {m : Mode} {x w : MachineState} {l r : Word}
    (b : SiblingPair m x w (Frames.addr 256) l r) :
    ∀ p : Word, 0x4bbcd8 ≤ p.toNat → w.getMem p = x.getMem p := by
  intro p hp
  apply b.keep p
  rintro rfl
  exact absurd hp (by decide)

#print axioms SiblingPair.keep_above_first
end Alias29.U2752.HT3.Launch
