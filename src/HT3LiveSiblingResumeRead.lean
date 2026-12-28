import HT3LaunchSibling2752

/-! Statement and proofs; built by the lead before landing.

After a sibling pair and a kept seek step, every word but the parent cursor is as before the step. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.resume_read {m : Mode} {x y w : MachineState} {par l r : Word}
    (kept : TopSeek.Kept x y) (b : SiblingPair m y w par l r) :
    ∀ p, p ≠ par + 24 → w.getMem p = x.getMem p :=
  fun p ne => (b.keep p ne).trans (congrFun kept.mem p)

#print axioms SiblingPair.resume_read
end Alias29.U2752.HT3.Launch
