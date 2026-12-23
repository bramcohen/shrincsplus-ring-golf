import Alias29TreeLeafBase

/-! UNTESTED. The leaf field of `packHdr0` is the 12 bits starting at bit 16; it is recovered from the
packed header word whatever the second index, the step (nonce) and the high mask are. -/
namespace Alias29.Images.FieldTree

/-- UNTESTED. Bits 16 to 27 of the packed header word are the leaf index modulo 4096. -/
theorem packHdr0_leaf_field (tag kind layer idx1 idx2 step hiMask : Nat) :
    ((packHdr0 tag kind layer idx1 idx2 step hiMask).toNat >>> 16) % 4096 = idx1 % 4096 := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- UNTESTED. For a leaf below 4096, a legal nonce (as the step) and a 24-bit mask, the leaf field of
the packed WOTS leaf header is the leaf. -/
theorem packHdr0_leaf_recovered (layer lf nonce hiMask : Nat) (hlf : lf < 4096) (hn : nonce < 128)
    (hhi : hiMask < 2 ^ 24) :
    ((packHdr0 0 KIND_WOTS_LEAF layer lf 0 nonce hiMask).toNat >>> 16) % 4096 = lf := by
  have := packHdr0_leaf_field 0 KIND_WOTS_LEAF layer lf 0 nonce hiMask
  rw [this]
  exact Nat.mod_eq_of_lt hlf

#print axioms packHdr0_leaf_field
#print axioms packHdr0_leaf_recovered
end Alias29.Images.FieldTree
