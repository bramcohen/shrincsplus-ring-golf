import Uniform2754OrderedMenuCheck
import Uniform2754HighEndpointLink
/-!
UNTESTED (not built by the author).

Piece (25): `OrderedMenuCheck` applied to `Link.Cell` itself (with w5's `Cell` that starts at `j = 26`).

* `cell_bounds`: `Link.Cell k e j m` gives `26 <= j`, `j < 36` and `j < 33 or m <= 3` (from the definition only);
* `orderedMenu_of_cell`: a cell of size `m + 3` and load `e + 1` within `maxSize` and `maxLoad` of its date is on the
  menu, with the date range supplied by `cell_bounds`;
* `orderedMenu_of_link_cell_late`: at `33 <= j` the size bound comes from the cell restriction too, so only the
  load `e + 1 <= 77` is left.

* `cell_load_late` / `orderedMenu_of_link_cell_dates34_36`: from date 33 on the load bound `e + 1 <= 77` is
  `HighSource.endpointRange` (tierCheck), so the menu for dates 34..36 holds for every cell, no data left.

Consumer: the `menu` hypothesis of `OrderedSoundSkeleton.orderedSound_of_bound` and
`OrderedEndpointPriced.endpointPriced_of_ordered_price`: dates 34..36 reduce to the load bound alone, dates 27..33
to the size and load facts of `OrderedMenuCheck`.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedMenu
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem cell_bounds {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m) :
    26 ≤ j ∧ j < 36 ∧ (j < 33 ∨ m.val ≤ 3) := by
  obtain ⟨h1, h2⟩ := h
  rcases h1 with ⟨_, a, b⟩ | ⟨_, a, b⟩
  · exact ⟨a, by omega, h2⟩
  · exact ⟨by omega, b, h2⟩

theorem orderedMenu_of_cell {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m)
    (hs : m.val + 3 ≤ maxSize (j + 1)) (hl : e + 1 ≤ maxLoad (j + 1)) :
    orderedMenu (j + 1) (m.val + 3) (e + 1) := by
  obtain ⟨a, b, _⟩ := cell_bounds h
  exact orderedMenu_of_bounds a b hs hl

theorem orderedMenu_of_link_cell_late {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m)
    (hj : 33 ≤ j) (he : e + 1 ≤ 77) : orderedMenu (j + 1) (m.val + 3) (e + 1) := by
  obtain ⟨_, b, c⟩ := cell_bounds h
  have hm : m.val ≤ 3 := by rcases c with c | c <;> omega
  exact orderedMenu_of_cell_late hj b hm he

/-- From date 33 on (`32 <= j`) a cell is a `HighSource.dest` cell, so its load is bounded by `tierCheck`. -/
theorem cell_load_late {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m) (hj : 32 ≤ j) :
    e + 1 ≤ 77 := by
  obtain ⟨h1, _⟩ := h
  rcases h1 with ⟨_, _, b⟩ | ⟨a, _, _⟩
  · omega
  · exact (Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.endpointRange a).2

/-- Dates 34 to 36 (`33 <= j`): the ordered menu holds for every cell, with no further data. -/
theorem orderedMenu_of_link_cell_dates34_36 {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m)
    (hj : 33 ≤ j) : orderedMenu (j + 1) (m.val + 3) (e + 1) :=
  orderedMenu_of_link_cell_late h hj (cell_load_late h (by omega))

#print axioms cell_bounds
#print axioms orderedMenu_of_cell
#print axioms orderedMenu_of_link_cell_late
#print axioms cell_load_late
#print axioms orderedMenu_of_link_cell_dates34_36

end Uniform2754.OrderedMenu
