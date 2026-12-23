import Alias29TreePrf

/-! UNTESTED. The low 40 bits of header word 0 as built by `packHdr0` are the tag, kind, layer, leaf, second index
and step fields; the 24-bit high mask sits above them and never changes them. -/
namespace Alias29.Images.FieldTree

/-- UNTESTED. The low 40 bits of `packHdr0`, read as a number. -/
theorem packHdr0_low40 (tag kind layer idx1 idx2 step hiMask : Nat) :
    (packHdr0 tag kind layer idx1 idx2 step hiMask).toNat % 2 ^ 40 =
      (tag % 256) + (kind % 16) * 2 ^ 8 + (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 +
        (idx2 % 32) * 2 ^ 28 + (step % 128) * 2 ^ 33 := by
  unfold packHdr0
  rw [BitVec.toNat_ofNat]
  omega

/-- UNTESTED. The low 40 bits of the header word do not depend on the high mask. -/
theorem packHdr0_low40_mask (tag kind layer idx1 idx2 step hi hi' : Nat) :
    (packHdr0 tag kind layer idx1 idx2 step hi).toNat % 2 ^ 40 =
      (packHdr0 tag kind layer idx1 idx2 step hi').toNat % 2 ^ 40 := by
  rw [packHdr0_low40, packHdr0_low40]

#print axioms packHdr0_low40
#print axioms packHdr0_low40_mask
end Alias29.Images.FieldTree
