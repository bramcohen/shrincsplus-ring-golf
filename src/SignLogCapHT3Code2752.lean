import SignLogImage2752
import SignLogTransport2752
import TopCall2752
import HT3Matched2752
import HT3FrameRows2752
import TreeLeafSetup2752

/-!
The HT3 call of the capped sign image has the installed signer's code.

A walk from the call at 0x5808 along jumps, branches and fallthrough reaches exactly the words
of [0x5808, 0x621c), 645 words, with inner calls to 0x5e04 and 0x6164 only, and all four
`jalr` there are returns. None of these words is among `SignerLog.changed`.

* `clear_range` : every word index from 4610 to 5254 is below 7964 and unchanged.
* `lift` : a `CodeAt Signer.image` window inside [0x5808, 0x621c) is a window of
  `SignerLog.image`.
* `call`, `blocks`, `frames`, `leaf` : the code structures that the HT3 signer proofs take,
  for `SignerLog.image` at the installed addresses.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (CodeAt)

theorem changed_outside : ∀ x ∈ changed, x < 4610 ∨ 5255 ≤ x := by decide +kernel

theorem clear_range (i : ℕ) (lo : 4610 ≤ i) (hi : i < 5255) : i < 7964 ∧ i ∉ changed := by
  refine ⟨by omega, fun m => ?_⟩
  rcases changed_outside i m with a | a <;> omega

theorem lift {pc : Word} {code : List (BitVec 32)} (h : CodeAt Signer.image pc code)
    (lo : 0x5808 ≤ pc.toNat) (hi : pc.toNat + 4 * code.length ≤ 0x621c) :
    CodeAt image pc code := by
  refine codeAt h fun j hj => ?_
  have e : idx pc = (pc.toNat - 0x1000) / 4 := rfl
  rw [e]
  exact clear_range _ (by omega) (by omega)

set_option maxRecDepth 16000 in
theorem call : TopCall.Code image 0x5808 :=
  ⟨lift TopCall.signer.enter (by decide) (by decide),
   lift TopCall.signer.exit (by decide) (by decide)⟩

set_option maxRecDepth 18500 in
set_option maxHeartbeats 1800000 in
theorem blocks : Matched.Blocks image 0x5808 :=
  ⟨lift Matched.signer.hash (by decide) (by decide),
   lift Matched.signer.twins (by decide) (by decide),
   lift Matched.signer.scan (by decide) (by decide),
   ⟨lift Matched.signer.batch.batch (by decide) (by decide),
    lift Matched.signer.batch.combine (by decide) (by decide)⟩⟩

set_option maxRecDepth 16000 in
theorem frames : CodeAt image 0x583c Frames.code :=
  lift Frames.signer_at (by decide) (by decide)

set_option maxRecDepth 18500 in
set_option maxHeartbeats 1800000 in
theorem leaf : CodeAt image 24068 TreeLeaf.code :=
  lift TreeLeaf.signer_at (by decide) (by decide)

#print axioms changed_outside
#print axioms clear_range
#print axioms lift
#print axioms call
#print axioms blocks
#print axioms frames
#print axioms leaf

end Alias29.U2752.SignerLog.HT3
