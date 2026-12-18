import RootAtoms
import CellWeights
import TerminalPool
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Measure Finset
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

abbrev Hist (i : Fin 31) := Fin (load i) → Choice
def obs (i : Fin 31) (H : Hist i) := RootPrice.amount (layer i) H
def total (w : Row) (g : ℚ → ℚ) :=
  ∑ i, Cells.weight w i * umean (Hist i) (fun H => g (obs i H))

-- Use the exact observed passing mass. No direct/repair allocation
-- is required for this reduction. The empty item list claims no discount.
def entry (w : Row) (i : Fin 31) (H : Hist i) : Entry :=
  let h : 0 ≤ obs i H := umean_nonneg (RootPrice.nn _ _)
  ⟨slot (layer i),load i,validLoad i,[],Cells.weight w i / Fintype.card (Hist i),
    div_nonneg (Cells.nonneg w i) (by positivity),obs i H,h,obs i H,h,
    by simp [RepairPool.gross,RepairPool.full]⟩

def entries (w : Row) :=
  univ.toList.flatMap fun i : Fin 31 => univ.toList.map (entry w i)

theorem flatten {α : Type} (xs : List α) (f : α → List ℚ) :
    (xs.flatMap f).sum = (xs.map (fun a => (f a).sum)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]

theorem average (w : Row) (g : ℚ → ℚ) :
    ((entries w).map (fun e => e.weight * g e.observed)).sum = total w g := by
  unfold entries total
  rw [List.map_flatMap,flatten,Finset.sum_map_toList]
  apply sum_congr rfl
  intro i _
  simp only [List.map_map,Function.comp_def]
  exact weighted (Cells.weight w i) (fun H => g (obs i H))

theorem exactCost (w : Row) : Measure.excess (entries w) +
    Measure.square (entries w)/(4*d .equal) = total w price := by
  rw [← average]
  unfold Measure.excess Measure.square
  simp only [price,div_eq_mul_inv,
    mul_add]
  induction entries w with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Entry.excess,Entry.square]
    linarith only [ih]

def raw (w : Row) (back : Raw) (z : ℚ) := pool back (entries w) z

theorem within {w : Row} {back : Raw} (b : Inactive w back) {z : ℚ} (hz : 0 ≤ z)
    (first : total w id + z ≤ Flex.ratio * (part true w).m)
    (fit : total w price + z ≤ Flex.active w) :
    Flex.Bounds w (raw w back z) := by
  have m : Measure.mean (entries w) + z ≤ Flex.ratio * (part true w).m := by
    rw [← average] at first
    exact first
  let s := witness b (entries w) z hz m
  refine ⟨s.mean,s.high,s.fire,s.heavy,s.lower,?_⟩
  have hd := (repricing .equal).1
  have v := div_le_div_of_nonneg_right s.variance (show 0 ≤ 4*d .equal by positivity)
  rw [add_div] at v
  have h := s.path
  rw [← exactCost] at fit
  change Measure.excess s.es + Measure.square s.es/(4*d .equal) + s.extra ≤ Flex.active w at fit
  unfold raw Flex.payAll Shared.payAll Flex.budget Flex.inactive Shared.inactive
  unfold Measure.excess Measure.square at fit
  linarith only [h,v,fit]
theorem close (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (back : Row → Raw) (z : Row → ℚ)
    (background : ∀ w ∈ tightTable, Inactive w (back w))
    (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (first : ∀ w ∈ tightTable, total w id + z w ≤ Flex.ratio * (part true w).m)
    (fit : ∀ w ∈ tightTable, total w price + z w ≤ Flex.active w)
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      RateAudit.Evidence q p w (raw w (back w) (z w))) :
    p ≤ q * (Flex.tighter/2^127) :=
  RateAudit.close q low high p (fun w => raw w (back w) (z w))
    (fun w hw => within (background w hw) (pos w hw) (first w hw) (fit w hw)) game
#print axioms close
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger
