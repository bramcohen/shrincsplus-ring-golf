import Uniform2754LightWindowCheck

/-! UNTESTED. Check all four fields of every paired cell against
computable upper bounds. Only the proof relating the bounds to the
original rows mentions the cold and tariff definitions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 2600000

structure CellBounds where
  cold0 : ℕ → ℕ → ℕ
  cold2 : ℕ → ℕ → ℕ
  price01 : ℕ → ℕ → ℕ
  price23 : ℕ → ℕ → ℕ

def checkCells (r : RowWitness) (B : CellBounds) : Bool :=
  let n := min 25 r.M+1
  let size := n * (2*r.M+3-n)
  let price := fun t => if t < size then coldField r.b r.Y (size-1-t) else 0
  (List.range n).all fun a =>
    let start := a * (2*r.M+3-a)
    let width := r.M-a+1
    (List.range width).all fun j =>
      let u := start+j
      let v := start+(width+j)
      decide (B.cold0 a j ≤ coldField r.b r.X u ∧ B.cold2 a j ≤ coldField r.b r.X v ∧
        B.price01 a j ≤ price u ∧ B.price23 a j ≤ price v)

def CellBounds.Valid (B : CellBounds) (F : FeeTable) (i : Fin 3) (q : ℕ)
    (inc fst : Bool) (w : Window) (x M : ℕ) : Prop :=
  let z := WideFinal.advance w (x%(q+1)) (x/(q+1))
  let T := tableJ F i q inc fst (nearWindow w) (x%(q+1)) (x/(q+1))
  ∀ a < min 25 M+1, ∀ j < M-a+1,
    coldRows q 0 z 0 0 a j ≤ B.cold0 a j ∧ coldRows q 2 z 0 0 a j ≤ B.cold2 a j ∧
    T 0 a j + T 1 a j ≤ B.price01 a j ∧ T 2 a j + T 3 a j ≤ B.price23 a j

theorem rowCells_of_check {F : FeeTable} {i : Fin 3} {q : ℕ} {inc fst : Bool}
    {w : Window} {x : ℕ} {r : RowWitness} {B : CellBounds}
    (valid : B.Valid F i q inc fst w x r.M) (ok : checkCells r B = true) :
    RowCells F i q inc fst w x r := by
  intro a ha j hj
  simp only [checkCells, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ok
  obtain ⟨c, d, e, f⟩ := ok a ha j hj
  obtain ⟨c', d', e', f'⟩ := valid a ha j hj
  simp only [coldPrice, pairSize_closed, pairOffset_closed r.M a (by omega)]
  exact ⟨c'.trans c, d'.trans d, e'.trans e, f'.trans f⟩

#print axioms rowCells_of_check
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
