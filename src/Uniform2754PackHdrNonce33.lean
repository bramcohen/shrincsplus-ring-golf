import Alias29TreeLeafBase

/-! UNTESTED. The step field of `packHdr0` is the 7 bits 33 to 39 of the packed header word. The WOTS leaf
header carries the nonce there, so the nonce is recovered from the packed
word whatever the high mask is. -/
namespace Alias29.Images.FieldTree

/-- UNTESTED. Bits 33 to 39 of the packed header word are the step modulo 128. -/
theorem packHdr0_step_field (tag kind layer idx1 idx2 step hiMask : Nat) :
    ((packHdr0 tag kind layer idx1 idx2 step hiMask).toNat >>> 33) % 128 = step % 128 := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- UNTESTED. For a nonce below 128 the step field of the packed WOTS leaf header is the nonce, for
every high mask. -/
theorem packHdr0_nonce_recovered (layer lf nonce hiMask : Nat) (hn : nonce < 128) :
    ((packHdr0 0 KIND_WOTS_LEAF layer lf 0 nonce hiMask).toNat >>> 33) % 128 = nonce := by
  rw [packHdr0_step_field]
  exact Nat.mod_eq_of_lt hn

#print axioms packHdr0_step_field
#print axioms packHdr0_nonce_recovered
end Alias29.Images.FieldTree
