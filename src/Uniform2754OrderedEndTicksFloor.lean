import Uniform2754OrderedMenuOfCoverage
/-!
UNTESTED (not built by the author).

Piece (57): `1 <= endTicks` on EVERY cell of the archived end table, hence on the ordered (unprojected) cells.

The review retains `usedTicks = 1 + ceil(used * 1025 * 1024)` ticks per cell, so the stored `EndTable.endRow` entries are all at
least one.  This is a finite check over `EndTable.cells` (`Icc 0 2 x Icc 29 77 x Icc 26 35`, nine sizes), cut by width so
each theorem is its own small kernel term:

* `endTicks_pos_width0`, `endTicks_pos_width1`, `endTicks_pos_width2`: `decide +kernel` over `n in 29..77`, `j in 26..35`,
  `m < 9`;
* `one_le_endTicks`: any width `k : Fin 3`, `29 <= n <= 77`, `26 <= j <= 35`, `m < 9`;
* `one_le_endTicks_of_cell`: for every `Link.Cell k e j m` (using `OrderedMenu.cell_range`): `1 <= endTicks k (e+1) j m`.

This is the `1 <= endTicks` input of `Good` / `endpointPriced_of_good`, for all ordered cells at once.  If a width fails
(some stored entry is zero), the failing cell is the exact input to report.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem endTicks_pos_width0 : ∀ n ∈ Finset.Icc 29 77, ∀ j ∈ Finset.Icc 26 35, ∀ m ∈ Finset.range 9,
    1 ≤ EndTable.endTicks 0 n j m := by decide +kernel

theorem endTicks_pos_width1 : ∀ n ∈ Finset.Icc 29 77, ∀ j ∈ Finset.Icc 26 35, ∀ m ∈ Finset.range 9,
    1 ≤ EndTable.endTicks 1 n j m := by decide +kernel

theorem endTicks_pos_width2 : ∀ n ∈ Finset.Icc 29 77, ∀ j ∈ Finset.Icc 26 35, ∀ m ∈ Finset.range 9,
    1 ≤ EndTable.endTicks 2 n j m := by decide +kernel

theorem one_le_endTicks (k : Fin 3) (n j m : ℕ) (hn1 : 29 ≤ n) (hn2 : n ≤ 77) (hj1 : 26 ≤ j) (hj2 : j ≤ 35)
    (hm : m < 9) : 1 ≤ EndTable.endTicks k.val n j m := by
  have hn : n ∈ Finset.Icc 29 77 := Finset.mem_Icc.mpr ⟨hn1, hn2⟩
  have hj : j ∈ Finset.Icc 26 35 := Finset.mem_Icc.mpr ⟨hj1, hj2⟩
  have hm' : m ∈ Finset.range 9 := Finset.mem_range.mpr hm
  fin_cases k
  · exact endTicks_pos_width0 n hn j hj m hm'
  · exact endTicks_pos_width1 n hn j hj m hm'
  · exact endTicks_pos_width2 n hn j hj m hm'

theorem one_le_endTicks_of_cell {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m) :
    1 ≤ EndTable.endTicks k.val (e + 1) j m.val := by
  obtain ⟨hn1, hn2, _⟩ := Uniform2754.OrderedMenu.cell_range h
  have hj : 26 ≤ j ∧ j ≤ 35 := by
    obtain ⟨h1, _⟩ := h
    rcases h1 with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;> omega
  exact one_le_endTicks k (e + 1) j m.val hn1 hn2 hj.1 hj.2 m.isLt

#print axioms one_le_endTicks
#print axioms one_le_endTicks_of_cell

end Uniform2754.PriceBridge
