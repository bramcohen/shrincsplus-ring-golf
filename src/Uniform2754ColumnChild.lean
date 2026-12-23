import Uniform2754ColumnNodeWord

/-! UNTESTED. Each child node of a legal column site is pinned down by its words in the query: the left child `a` by
bit 40 of the tag and words 2 and 3, the right child `b` by bit 41 and words 4 and 5. -/
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images
noncomputable section
namespace Site

/-- UNTESTED. The left child equals `y` iff bit 40 of the tag and words 2 and 3 match `y`. -/
theorem left_iff {x : Site} (h : x.ok) (y : Node) :
    x.a = y ↔ ((x.tag / 2 ^ 40) % 2 = y.toNat / 2 ^ 128 ∧ x.words 2 = y.extractLsb' 0 64 ∧
      x.words 3 = y.extractLsb' 64 64) := by
  rw [tag_left_top h]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨a, b, c⟩
    exact limbs a (by simpa only [words] using b) (by simpa only [words] using c)

/-- UNTESTED. The right child equals `y` iff bit 41 of the tag and words 4 and 5 match `y`. -/
theorem right_iff {x : Site} (h : x.ok) (y : Node) :
    x.b = y ↔ ((x.tag / 2 ^ 41) % 2 = y.toNat / 2 ^ 128 ∧ x.words 4 = y.extractLsb' 0 64 ∧
      x.words 5 = y.extractLsb' 64 64) := by
  rw [tag_right_top h]
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨a, b, c⟩
    exact limbs a (by simpa only [words] using b) (by simpa only [words] using c)

#print axioms left_iff
#print axioms right_iff
end Site
end
end Alias29.Shortage
