import Alias29ColumnWire

/-! UNTESTED. Word 0 of `Site.query`: its low 40 bits are the site (level, index, count) and do not depend on the
two nodes; the node top bits sit in bits 40 and 41. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images
noncomputable section
namespace Site

/-- UNTESTED. The low 40 bits of the tag of a legal site. -/
theorem tag_low40 {x : Site} (h : x.ok) :
    x.tag % 2 ^ 40 = 0x3200 + 65536 * x.i + 2 ^ 28 * (x.k - 1) + 2 ^ 33 * x.n := by
  have ha := x.a.isLt
  have hb := x.b.isLt
  unfold Site.ok at h
  unfold tag
  omega

/-- UNTESTED. The low 40 bits of word 0 of the query of a legal site. -/
theorem word0_low40 {x : Site} (h : x.ok) :
    (x.words 0).toNat % 2 ^ 40 = 0x3200 + 65536 * x.i + 2 ^ 28 * (x.k - 1) + 2 ^ 33 * x.n := by
  have e : (x.words 0).toNat = x.tag := by
    simp only [words, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (tag_fields h).1
  rw [e]
  exact tag_low40 h

/-- UNTESTED. Two legal sites with the same level, index and count have the same low 40 bits in word 0, whatever
their two nodes are. -/
theorem word0_site_mask {x y : Site} (hx : x.ok) (hy : y.ok) (hk : x.k = y.k) (hi : x.i = y.i)
    (hn : x.n = y.n) : (x.words 0).toNat % 2 ^ 40 = (y.words 0).toNat % 2 ^ 40 := by
  rw [word0_low40 hx, word0_low40 hy, hk, hi, hn]

#print axioms word0_low40
#print axioms word0_site_mask
end Site
end
end Alias29.Shortage
