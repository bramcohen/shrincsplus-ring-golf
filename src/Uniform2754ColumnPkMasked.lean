import Uniform2754ColumnSiteWord
import Uniform2754PkMasked

/-! UNTESTED. Masked form of `Site.merge_ne` and `Site.repeat_ne`: the low 40 bits of a legal column site header
(bit 31 clear) differ from those of the merge and repeat headers (bit 31 set), for every mask and child. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree
noncomputable section
namespace Site

/-- UNTESTED. A legal column site header differs from the merge header in its low 40 bits. -/
theorem low40_ne_merge {x : Site} (h : x.ok) (p : Startup.Node × Startup.Node) :
    (x.words 0).toNat % 2 ^ 40 ≠ (unpackWord (Pk.merge p).2 0).toNat % 2 ^ 40 := by
  rw [word0_low40 h, pkMerge_word0]
  unfold Site.ok at h
  omega

/-- UNTESTED. A legal column site header differs from every repeat header in its low 40 bits. -/
theorem low40_ne_repeat {x : Site} (h : x.ok) (j : Nat) (a : BitVec 256) :
    (x.words 0).toNat % 2 ^ 40 ≠ (unpackWord (Pk.repeatQ j a).2 0).toNat % 2 ^ 40 := by
  rw [word0_low40 h, pkRepeat_word0]
  unfold Site.ok at h
  omega

#print axioms low40_ne_merge
#print axioms low40_ne_repeat
end Site
end
end Alias29.Shortage
