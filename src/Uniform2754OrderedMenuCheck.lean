import Uniform2754OrderedMenu
/-!
UNTESTED (not built by the author).

Piece (22): what the `menu` hypothesis of `OrderedSoundSkeleton.orderedSound_of_bound` needs, date by date.  A cell
`Link.Cell k e j m` (after the date-26 fix: `26 <= j < 36` and `j < 33 or m <= 3`) at review date `t = j + 1` has size
`m + 3`, load `e + 1`; the ordered menu wants `27 <= t <= 36`, `size <= maxSize t`, `load <= maxLoad t`.

* `orderedMenu_of_bounds`: the menu from the four numeric facts;
* `size_le_maxSize_late`: for `33 <= j` the cell restriction `m <= 3` gives `m + 3 <= maxSize (j + 1)` (= 6) with
  no further data: dates 34..36 need only the load;
* `size_le_maxSize_t33`: at `j = 32` (date 33) the menu needs `m <= 5`;
* `size_le_maxSize_early`: at `j + 1 <= 32` the menu needs `m <= 7`.

So the finite checks left to data are exactly: unprojected cells at dates 27..33 with the oversize classes
(`m = 8` before date 33, `m >= 6` at date 33) must not occur (they are projected), and the load of unprojected
cells is at most `53` (dates 27..32) or `77` (dates 33..36).

Consumer: the `menu` hypothesis of `OrderedSoundSkeleton.orderedSound_of_bound` / `OrderedSoundTerm`.  Nothing
else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedMenu

theorem orderedMenu_of_bounds {j m e : ℕ} (h26 : 26 ≤ j) (h36 : j < 36)
    (hs : m + 3 ≤ maxSize (j + 1)) (hl : e + 1 ≤ maxLoad (j + 1)) :
    orderedMenu (j + 1) (m + 3) (e + 1) :=
  ⟨by omega, by omega, by omega, hs, hl⟩

theorem size_le_maxSize_late {j m : ℕ} (hj : 33 ≤ j) (hm : m ≤ 3) : m + 3 ≤ maxSize (j + 1) := by
  unfold maxSize; split_ifs <;> omega

theorem size_le_maxSize_t33 {j m : ℕ} (hj : j = 32) (hm : m ≤ 5) : m + 3 ≤ maxSize (j + 1) := by
  subst hj; unfold maxSize; split_ifs <;> omega

theorem size_le_maxSize_early {j m : ℕ} (hj : j + 1 ≤ 32) (hm : m ≤ 7) : m + 3 ≤ maxSize (j + 1) := by
  unfold maxSize; split_ifs <;> omega

theorem load_le_maxLoad_early {j e : ℕ} (hj : j + 1 ≤ 32) (he : e + 1 ≤ 53) : e + 1 ≤ maxLoad (j + 1) := by
  unfold maxLoad; split_ifs <;> omega

theorem load_le_maxLoad_late {j e : ℕ} (hj : 32 < j + 1) (he : e + 1 ≤ 77) : e + 1 ≤ maxLoad (j + 1) := by
  unfold maxLoad; split_ifs <;> omega

/-- Dates 34..36: the cell restriction `m <= 3` and the load bound give the menu. -/
theorem orderedMenu_of_cell_late {j m e : ℕ} (hj : 33 ≤ j) (h36 : j < 36) (hm : m ≤ 3)
    (he : e + 1 ≤ 77) : orderedMenu (j + 1) (m + 3) (e + 1) :=
  orderedMenu_of_bounds (by omega) h36 (size_le_maxSize_late hj hm)
    (load_le_maxLoad_late (by omega) he)

#print axioms orderedMenu_of_bounds
#print axioms orderedMenu_of_cell_late

end Uniform2754.OrderedMenu
