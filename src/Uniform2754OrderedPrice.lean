import Uniform2754OrderedMenu
import Uniform2754OrderedLoadIndex
/-!
UNTESTED (not built by the author).

Piece (8) of the ordered branch: the assembly skeleton.  The review prices each cell as
`used = min(projected, ordered)` (`HighEndpointLink`, "THE MODEL"); the ordered price exists only on the
menu (`OrderedMenu.orderedMenu`), read at the indexed load (`OrderedLoad.indexLoad`) at dates 27..32.

* `orderedPrice t m q price`: `some (price load)` on the menu, `none` off it, where `price` is the
  per-load ordered price (the sum of the fee pieces, still to be assembled) and `load` is `indexLoad q`
  at dates `t <= 32`, `q` itself later;
* `usedPrice proj ord`: `min proj o` when an ordered price `o` exists, `proj` otherwise;
* `menu_indexLoad_iff`: at dates 27..32 the menu does not care whether it is asked at `q` or at `indexLoad q`
  (both are `<= 53` together);
* `usedPrice_le_proj`, `usedPrice_le_ord`, `usedPrice_eq_proj_of_none`: the three facts `BookedCovers`
  needs about `used`.

Consumer: the ordered cells of `Link.OrderedSound` and `Link.BookedCovers`, whose `O` this will instantiate once
`price` is assembled from `OrderedAssignFee`, `OrderedTerminalFee` and `OrderedOmission`.  Nothing else uses it
yet.

No `sorry`.
-/
namespace Uniform2754.OrderedPrice
open Uniform2754.OrderedMenu Uniform2754.OrderedLoad

/-- The ordered price of size `m` at load `q`, date `t`: only on the menu. -/
def orderedPrice (t m q : ℕ) (price : ℕ → ℚ) : Option ℚ :=
  if orderedMenu t m q then some (price (if t ≤ 32 then indexLoad q else q)) else none

/-- `used = min(projected, ordered)`; just `projected` when there is no ordered price. -/
def usedPrice (proj : ℚ) : Option ℚ → ℚ
  | none => proj
  | some o => min proj o

/-- At dates 27..32 the menu is the same at `q` and at its indexed load. -/
theorem menu_indexLoad_iff {t m q : ℕ} (h27 : 27 ≤ t) (h32 : t ≤ 32) :
    orderedMenu t m (indexLoad q) ↔ orderedMenu t m q := by
  rw [menu_early h27 h32, menu_early h27 h32]
  constructor
  · rintro ⟨h3, h10, h53⟩
    exact ⟨h3, h10, (le_indexLoad q).trans h53⟩
  · rintro ⟨h3, h10, h53⟩
    exact ⟨h3, h10, indexLoad_le_fiftythree h53⟩

theorem orderedPrice_none {t m q : ℕ} {price : ℕ → ℚ} (h : ¬ orderedMenu t m q) :
    orderedPrice t m q price = none := by
  unfold orderedPrice; simp [h]

theorem orderedPrice_some {t m q : ℕ} {price : ℕ → ℚ} (h : orderedMenu t m q) :
    orderedPrice t m q price = some (price (if t ≤ 32 then indexLoad q else q)) := by
  unfold orderedPrice; simp [h]

theorem usedPrice_le_proj (proj : ℚ) (ord : Option ℚ) : usedPrice proj ord ≤ proj := by
  cases ord with
  | none => exact le_rfl
  | some o => exact min_le_left _ _

theorem usedPrice_le_ord (proj o : ℚ) : usedPrice proj (some o) ≤ o :=
  min_le_right _ _

theorem usedPrice_eq_proj_of_none (proj : ℚ) : usedPrice proj none = proj := rfl

/-- Whatever `used` is bounded by on the projected side or the ordered side carries over. -/
theorem usedPrice_le {proj : ℚ} {ord : Option ℚ} {b : ℚ}
    (h : proj ≤ b ∨ ∃ o, ord = some o ∧ o ≤ b) : usedPrice proj ord ≤ b := by
  rcases h with h | ⟨o, rfl, ho⟩
  · exact (usedPrice_le_proj proj ord).trans h
  · exact (usedPrice_le_ord proj o).trans ho

theorem usedPrice_mono_proj {p p' : ℚ} (h : p ≤ p') (ord : Option ℚ) :
    usedPrice p ord ≤ usedPrice p' ord := by
  cases ord with
  | none => exact h
  | some o => exact min_le_min h le_rfl

#print axioms menu_indexLoad_iff
#print axioms orderedPrice_some
#print axioms usedPrice_le_proj
#print axioms usedPrice_le
#print axioms usedPrice_mono_proj

end Uniform2754.OrderedPrice
