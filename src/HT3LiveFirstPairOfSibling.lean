import HT3LiveFirstPairUpper
import HT3LaunchCompare2752

/-! Statement and proofs; built by the lead before landing.

A sibling pair state for frame 256 with the first record and the slot area as left and right addresses is
a first pair, when the earlier state kept every word at or above 0x4bbcd8. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SiblingPair.first_pair_of_sibling {m : Mode} {s x w : MachineState}
    (b : SiblingPair m x w (Frames.addr 256) 0x4bbb50 0x4bbcb8)
    (back : ∀ p : Word, 0x4bbcd8 ≤ p.toNat → x.getMem p = s.getMem p) : FirstPair m s w :=
  ⟨b.pc,b.frame,b.mode,b.left,b.right,b.cursor.trans (by decide),b.first_pair_upper back⟩

#print axioms SiblingPair.first_pair_of_sibling
end Alias29.U2752.HT3.Launch
