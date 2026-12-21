import Uniform2754OrderedCoverage
import Uniform2754OrderedCellMenu
import Uniform2754OrderedEndpointPriced
/-!
UNTESTED (not built by the author).

Piece (27): the `menu` hypothesis of `OrderedEndpointPriced.endpointPriced_of_ordered_price` from the two table
coverage statements.

* `cell_range`: a `Link.Cell` has `29 <= e + 1 <= 77`, and `e + 1 < cutOf k` before date 33 (`fineDest` cells: `Active` gives
  `q < edgeCut k`, `fineLifts` gives `q <= e + 1`, and `fineEnd q <= max q 53`);
* `menu_of_coverage`: `Coverage` and `SizeCoverage` give the ordered menu for every unprojected cell;
* `endpointPriced_of_coverage`: `endpointPriced_of_ordered_price` with the `menu` argument replaced by
  `Coverage` and `SizeCoverage`.

Consumer: closes `menu` once `OrderedCoverageCheck` (`coverage_holds`, `size_coverage_holds`) passes.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- The size side, over the actual `AtBy` destinations (w5: all fine rows contain size 11, all `j = 32` rows are
exactly `[9, 10, 11]`): the oversize classes are projected at the loads that cells really have. -/
def SizeCoverageAt (k : Fin 3) : Prop :=
  ∀ i < 98, Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Active k (i + 1) →
    (∀ j < 32, 26 ≤ j → projB k (fineDest k (i + 1) + 1) j (8 : Fin 9) = true) ∧
    (∀ m : Fin 9, 6 ≤ m.val →
      projB k (Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.dest k (i + 1) + 1) 32 m = true)

instance (k : Fin 3) : Decidable (SizeCoverageAt k) := by unfold SizeCoverageAt; infer_instance

def SizeCoverage : Prop := ∀ k : Fin 3, SizeCoverageAt k

end Uniform2754.PriceBridge

namespace Uniform2754.OrderedMenu
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Uniform2754.PriceBridge

theorem cutOf_eq (k : Fin 3) :
    cutOf k = _root_.Short2755.Primary.RootGame.Alias29.Reentry.edgeCut k := by
  fin_cases k <;> first | decide | rfl

theorem cell_range {k : Fin 3} {e j : ℕ} {m : Fin 9} (h : Link.Cell k e j m) :
    29 ≤ e + 1 ∧ e + 1 ≤ 77 ∧ (j < 32 → e + 1 < cutOf k) := by
  obtain ⟨h1, _⟩ := h
  rcases h1 with ⟨⟨i, hi, act, hd⟩, a, b⟩ | ⟨⟨i, hi, act, hd⟩, a, b⟩
  · subst hd
    have s := activeSmall act
    have l := fineLifts k (i + 1) act
    have hc : i + 1 < _root_.Short2755.Primary.RootGame.Alias29.Reentry.edgeCut k := act.2
    have hk : 69 ≤ _root_.Short2755.Primary.RootGame.Alias29.Reentry.edgeCut k := by
      fin_cases k <;> decide
    have hk2 : _root_.Short2755.Primary.RootGame.Alias29.Reentry.edgeCut k ≤ 74 := by
      fin_cases k <;> decide
    have key : fineDest k (i + 1) + 1 < _root_.Short2755.Primary.RootGame.Alias29.Reentry.edgeCut k := by
      unfold fineDest fineEnd
      split_ifs <;> omega
    have u : fineDest k (i + 1) + 1 < cutOf k := by
      rw [cutOf_eq]
      exact key
    exact ⟨by omega, by omega, fun _ => u⟩
  · have r := Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.endpointRange
      (k := k) (e := e) ⟨i, hi, act, hd⟩
    exact ⟨r.1, r.2, fun hj => by omega⟩

theorem unprojected_size_le (hS : SizeCoverage) {k : Fin 3} {e j : ℕ} {m : Fin 9}
    (h : Link.Cell k e j m) (hu : ¬ proj k (e + 1) j m) : m.val + 3 ≤ maxSize (j + 1) := by
  obtain ⟨h1, hm⟩ := h
  rcases h1 with ⟨⟨i, hi, act, hd⟩, a, b⟩ | ⟨⟨i, hi, act, hd⟩, a, b⟩
  · have e1 : maxSize (j + 1) = 10 := by
      unfold maxSize
      rw [if_pos (by omega)]
    by_contra hc
    rw [e1] at hc
    have hm8 : m = (8 : Fin 9) := by
      apply Fin.ext
      have := m.isLt
      show m.val = 8
      omega
    subst hm8
    have g := (hS k i hi act).1 j (by omega) a
    rw [hd] at g
    exact hu (projB_proj g)
  · by_cases hj : 33 ≤ j
    · have e3 : maxSize (j + 1) = 6 := by
        unfold maxSize
        rw [if_neg (by omega), if_neg (by omega)]
      rw [e3]
      omega
    · have hj' : j = 32 := by omega
      subst hj'
      have e2 : maxSize (32 + 1) = 8 := by
        unfold maxSize
        rw [if_neg (by omega), if_pos (by omega)]
      by_contra hc
      rw [e2] at hc
      have g := (hS k i hi act).2 m (by omega)
      rw [hd] at g
      exact hu (projB_proj g)

theorem menu_of_coverage (hC : Coverage) (hS : SizeCoverage) {k : Fin 3} {e j : ℕ} {m : Fin 9}
    (h : Link.Cell k e j m) (hu : ¬ proj k (e + 1) j m) :
    orderedMenu (j + 1) (m.val + 3) (e + 1) := by
  obtain ⟨hr1, hr2, hr3⟩ := cell_range h
  obtain ⟨a, b, _⟩ := cell_bounds h
  by_cases hj : 33 ≤ j
  · exact orderedMenu_of_link_cell_dates34_36 h hj
  · have hs := unprojected_size_le hS h hu
    by_cases hj32 : j < 32
    · have hl := unprojected_load_le_53 hC hj32 a (hr3 hj32) hu
      have e1 : maxLoad (j + 1) = 53 := by
        unfold maxLoad
        rw [if_pos (by omega)]
      exact orderedMenu_of_bounds a b hs (by omega)
    · have e2 : maxLoad (j + 1) = 77 := by
        unfold maxLoad
        rw [if_neg (by omega)]
      exact orderedMenu_of_bounds a b hs (by omega)

#print axioms cell_range
#print axioms menu_of_coverage

end Uniform2754.OrderedMenu

namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem endpointPriced_of_coverage (hC : Coverage) (hS : SizeCoverage)
    (price : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (row : Link.CensusRow proj T M)
    (bound : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
        price k j m.val (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1))
    (booking : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 + ⌈Uniform2754.OrderedSoundSkeleton.orderedO price k (e+1) j m * (1025 * 1024)⌉₊ ≤
        EndTable.endTicks k.val (e+1) j m.val) :
    Link.EndpointPriced := by
  have menu : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) (e + 1) :=
    fun k e j m h hu => Uniform2754.OrderedMenu.menu_of_coverage hC hS h hu
  exact endpointPriced_of_ordered_price price row menu bound booking

#print axioms endpointPriced_of_coverage

end Uniform2754.PriceBridge
