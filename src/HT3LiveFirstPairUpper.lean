import HT3LiveSiblingUpper

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 keeps every word at or above 0x4bbcd8 as it was before the earlier
state, when the earlier state did. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.first_pair_upper {m : Mode} {s x w : MachineState} {l r : Word}
    (b : SiblingPair m x w (Frames.addr 256) l r)
    (back : ∀ p : Word, 0x4bbcd8 ≤ p.toNat → x.getMem p = s.getMem p) :
    ∀ p : Word, 0x4bbcd8 ≤ p.toNat → w.getMem p = s.getMem p := by
  intro p hp
  exact (b.keep_above_first p hp).trans (back p hp)

#print axioms SiblingPair.first_pair_upper
end Alias29.U2752.HT3.Launch
