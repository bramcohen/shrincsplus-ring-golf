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

#print axioms cell_bounds
#print axioms orderedMenu_of_cell
#print axioms orderedMenu_of_link_cell_late

end Uniform2754.OrderedMenu
