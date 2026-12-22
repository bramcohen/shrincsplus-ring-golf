import Uniform2754LightTriplePrice
import Uniform2754CompleteOrdered

/-! UNTESTED. The `three` field from the ordered price bound on main.

`three_of_ordered` is `three_of_cells` with the cell premise stated against any upper bound `P` of the triple
occurrence cost. `three_of_orderedTriple` instantiates `P` with the right-hand side of
`Forest.Physical.orderedTriple` (CompleteOrdered), which is valid on every `inRange` column.
Remaining premises: the cell units `u` against that price and `unitTotal u <= 1870230649 * 10^6`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

/-- The cell premise of `three_of_cells` with the occurrence cost replaced by an upper bound `P`. -/
def ThreeCells (P : Fin 28 → Fin 44 → Fin 3 → ℚ) (u : CellUnits) : Prop :=
  ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 → 4 < k.val+j.val →
    10^6 * Load.commonPrice k i * P i j k ≤ (u i j k : ℚ) / 10^12

theorem three_of_ordered (u : CellUnits) (P : Fin 28 → Fin 44 → Fin 3 → ℚ)
    (bound : ∀ (i : Fin 28) (j : Fin 44) (k : Fin 3), inRange j → 4 ≤ i.val+1 →
      occurrenceCost (shape j.val 3) k (i.val+1) ≤ P i j k)
    (cells : ThreeCells P u)
    (room : unitTotal u ≤ 1870230649 * 10^6) :
    totalCost tripleRows ≤ (Prices.targets exactRows).three := by
  refine three_of_cells u ?_ room
  intro i j k hj hi h
  refine le_trans (mul_le_mul_of_nonneg_left (bound i j k hj hi) ?_) (cells i j k hj hi h)
  have pos : 0 ≤ Load.commonPrice k i := by unfold Load.commonPrice Load.common; positivity
  positivity

#print axioms three_of_ordered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Contacts Cover Batch
open scoped Classical
noncomputable section

theorem three_of_orderedTriple
    (u : _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CellUnits)
    (cells : _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.ThreeCells
      (fun i j k => Load.unitCap k *
        avg (fun y => ∑ g ∈ filtered k (i.val+1) j.val 0, drawPrice k (i.val+1) j.val g y)) u)
    (room : _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.unitTotal u
      ≤ 1870230649 * 10^6) :
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.tripleRows ≤
    (_root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices.targets
      _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.exactRows).three :=
  _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.three_of_ordered u _
    (fun i j k hj hi => orderedTriple (n := i.val+1) (k := k) (j := j.val) ⟨hj.1, by have := hj.2; omega⟩)
    cells room

#print axioms three_of_orderedTriple
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
