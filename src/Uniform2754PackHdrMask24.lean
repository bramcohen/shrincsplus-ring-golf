import Alias29TreeFold

/-! UNTESTED. The upper 24 bits of the packed header word are the high mask; for at most 24 nodes, the mask of
their top bits is recovered exactly. -/
namespace Alias29.Images.FieldTree

/-- UNTESTED. Bits 40 and above of the packed header word are the high mask modulo 2^24. -/
theorem packHdr0_mask_field (tag kind layer idx1 idx2 step hiMask : Nat) :
    (packHdr0 tag kind layer idx1 idx2 step hiMask).toNat >>> 40 = hiMask % 2 ^ 24 := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- UNTESTED. For at most 24 nodes the upper 24 bits of the packed header word are the mask of their top
bits. -/
theorem packHdr0_mask_recovered (tag kind layer idx1 idx2 step : Nat) (nodes : List Node)
    (hlen : nodes.length ≤ 24) :
    (packHdr0 tag kind layer idx1 idx2 step (hiMaskOf nodes)).toNat >>> 40 = hiMaskOf nodes := by
  have h : hiMaskOf nodes < 2 ^ 24 :=
    lt_of_lt_of_le (hiMaskOf_lt_pow nodes) (Nat.pow_le_pow_right (by decide) hlen)
  rw [packHdr0_mask_field]
  exact Nat.mod_eq_of_lt h

#print axioms packHdr0_mask_field
#print axioms packHdr0_mask_recovered
end Alias29.Images.FieldTree
