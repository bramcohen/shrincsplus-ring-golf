import Alias29ColumnWire

/-! UNTESTED. In `Site.query` the left child `a` is carried by words 2 and 3 (its low limbs) and bit 40 of word 0
(its top bit); the right child `b` by words 4 and 5 and bit 41. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images
noncomputable section
namespace Site

/-- UNTESTED. Bit 40 of the tag is the top bit of the left child. -/
theorem tag_left_top {x : Site} (h : x.ok) : (x.tag / 2 ^ 40) % 2 = x.a.toNat / 2 ^ 128 := by
  have ha := x.a.isLt
  have hb := x.b.isLt
  unfold Site.ok at h
  unfold tag
  omega

/-- UNTESTED. Bit 41 of the tag is the top bit of the right child. -/
theorem tag_right_top {x : Site} (h : x.ok) : (x.tag / 2 ^ 41) % 2 = x.b.toNat / 2 ^ 128 := by
  have ha := x.a.isLt
  have hb := x.b.isLt
  unfold Site.ok at h
  unfold tag
  omega

/-- UNTESTED. Words 2 and 3 are the low limbs of the left child. -/
theorem words_left (x : Site) :
    x.words 2 = x.a.extractLsb