import Uniform2754OrderedMenuOfCoverage
/-!
UNTESTED (not built by the author).

Piece (57, second version): `1 <= endTicks` on the cells that EXIST in the archived end table.

Primary's build showed that the plain statement over the whole box `Icc 29 77 x Icc 26 35 x range 9` is false.  Reading the
stored `EndTable.endRow` shows exactly two kinds of zero entries and nothing else:

* the whole row is absent (`endRow k n j = []`, so `getD m 0 = 0`): only 686 of the 1470 `(k, n, j)` triples are stored (each
  load has the six fine dates 26..31, or the four coarse dates 32..35, or all ten at the cut);
* a stored row at a coarse date `j >= 33` has zeros at the sizes `m >= 4` (the cell condition `j < 33 or m <= 3` of
  `Link.Cell`).

So the statement that is true, and decidable, is guarded by these two facts, width by width:

* `endTicks_pos_width0/1/2`: `endRow w n j <> []` and `(j < 33 or m <= 3)` imply `1 <= endTicks w n j m`;
* `one_le_endTicks`: any `k : Fin 3`;
* `one_le_endTicks_of_cell`: for `Link.Cell k e j m` it needs ONLY that the row is stored, `hrow`, since `Link.Cell` itself gives
  `j < 33 or m <= 3`.

`hrow` (every ordered cell has its row stored) is the data item that remains of the `1 <= endTicks` input.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem endTicks_pos_width0 : ∀ n ∈ Finset.Icc 29 77, ∀ j ∈ Finset.Icc 26 35, ∀ m ∈ Finset.range 9,
    EndTable.endRow 0 n j ≠ [] → (j < 33 ∨ m ≤ 3) → 1 ≤ EndTable.endTicks 0 n j m := by decide +kernel

theorem endTicks_pos_width1 : ∀ n ∈ Finset.Icc 29 77, ∀ j ∈ Finset.Icc 26 35, ∀ m ∈ Finset.range 9,
    EndTable.endRow 1 n j ≠ [] → (j < 33 ∨ m ≤ 3) → 1 ≤ EndTable.endTicks 1 n j m := by decide +kernel

theorem endTicks_pos_width2 : ∀ n ∈ Finset.Icc 29 77, ∀ j ∈ Finset.Icc 26 35, ∀ m ∈ Finset.range 9,
    EndTable.endRow 2 n j ≠ [] → (j < 33 ∨ m ≤ 3) → 1 ≤ EndTable.endTicks 2 n j m := by decide +kernel

theorem one_le_endTicks (k : Fin 3) (n j m : ℕ) (hn1 : 29 ≤ n) (hn2 : n ≤ 77) (hj1 : 26 ≤ j) (hj2 : j ≤ 35)
    (hm : m < 9) (hrow : EndTable.endRow k.val n j ≠ []) (htail : j < 33 ∨ m ≤ 3) :
    1 ≤ EndTable.endTicks k.val n j m := by
  have hn : n ∈ Finset.Icc 29 77 := Finset.mem_Icc.mpr ⟨hn1, hn2⟩
  have hj : j ∈ Finset.Icc 26 35 := Finset.mem_Icc.mpr ⟨hj1, hj2⟩
  have hm' : m ∈ Finset.range 9 := Finset.mem_range.mpr hm
  fin_cases k
  · exact endTicks_pos_width0 n hn j hj m hm' hrow htail
  · exact endTicks_pos_width1 n hn j hj m hm' hrow htail
  · exact endTicks_pos_width2 n hn j hj m hm' hrow htail

theorem one_le_endTicks_of_cell {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m)
    (hrow : EndTable.endRow k.val (e + 1) j ≠ []) :
    1 ≤ EndTable.endTicks k.val (e + 1) j m.val := by
  obtain ⟨hn1, hn2, _⟩ := Uniform2754.OrderedMenu.cell_range h
  have hj : 26 ≤ j ∧ j ≤ 35 := by
    obtain ⟨h1, _⟩ := h
    rcases h1 with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;> omega
  exact one_le_endTicks k (e + 1) j m.val hn1 hn2 hj.1 hj.2 m.isLt hrow h.2

#print axioms one_le_endTicks
#print axioms one_le_endTicks_of_cell

end Uniform2754.PriceBridge
