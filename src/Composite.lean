import Actual
import Loads
import High
import RateBridge
namespace Short2755.Primary.Grid.Join.CoverageSplit
open Windows Credit Coverage ShrincsGolfCandidate.CodeW Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

structure Plan where
  weights : Fin 31 → ℚ
  nonneg : ∀ i, 0 ≤ weights i
  select : (i : Fin 31) → (Fin (load i) → Choice) → Choice → Option Bool
  assign : ∀ i H, Allocation (layer i) H (select i H)
  back : List Background
  extra : ℚ
  pos : 0 ≤ extra

def Plan.family (a : Plan) : Family :=
  ⟨a.weights,a.nonneg,fun i H => maj (layer i) H (a.select i H) (a.assign i H)⟩

def Plan.raw (a : Plan) (w : Row) :=
  pool (background a.back (Cap.U w) (Cap.F w)) a.family.es a.extra

def Plan.label (a : Plan) (i : Fin 31) (H : Fin (load i) → Choice) : Labelled where
  entry := (a.family.cell i).atom H
  width := 16*2^(layer i)
  keys := Finset.univ.toList
  paths := fun p => ((a.assign i H).item p).pair
  unique := Finset.nodup_toList _
  indexed := by
    change ((Finset.univ.toList.map (a.assign i H).item).map Item.pair) = _
    rw [List.map_map]
    rfl
  zero := by simp

def Plan.rows (a : Plan) :=
  ∑ i, ((Finset.univ.toList.map (fun H => detailed (a.label i H)))).sum

theorem rowsCover (a : Plan) :
    (a.family.es.map Entry.charge).sum ≤ a.rows := by
  rw [familyCost]
  apply Finset.sum_le_sum
  intro i _
  rw [←cellCost]
  have h := entries (Finset.univ.toList.map (a.label i))
  simp only [List.map_map,Function.comp_def] at h
  simp only [Cell.entries,List.map_map,Function.comp_def]
  exact h

-- The active cost is evaluated once. The row decomposition and the pooled
-- bound are interchangeable upper bounds for the same distribution.
structure CheckedPlan (w : Row) (a : Plan) : Prop where
  inactiveMean : Measure.A a.back ≤ (part false w).m
  inactiveHeavy : Measure.B a.back ≤ (part false w).h
  inactiveLight : Measure.C a.back / (4*d .equal) ≤ (part false w).l
  inactiveOff : Measure.E a.back ≤ (part false w).v
  activeMean : (∑ i, a.weights i * umean (Fin (load i) → Choice)
    (Measure.amount (layer i))) + a.extra ≤ Flex.ratio * (part true w).m
  payment : (a.rows ≤ Flex.active w - a.extra) ∨
    (∑ i, a.weights i * umean (Fin (load i) → Choice) (a.family.cost i)) ≤ Flex.active w - a.extra

theorem verified {w : Row} (hw : w ∈ tightTable) {a : Plan} (ok : CheckedPlan w a) :
    Flex.Bounds w (a.raw w) := by
  have b := Cap.fill hw a.back ok.inactiveMean ok.inactiveHeavy ok.inactiveLight ok.inactiveOff
  have m : mean a.family.es + a.extra ≤ Flex.ratio * (part true w).m := by
    rw [familyMean]; exact ok.activeMean
  apply connect (witness b a.family.es a.extra a.pos m)
  rw [witness_es,witness_extra,← le_sub_iff_add_le]
  rcases ok.payment with h|h
  · exact (rowsCover a).trans h
  · rw [familyCost]; exact h

theorem close (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (a : Row → Plan)
    (costs : ∀ w ∈ tightTable, CheckedPlan w (a w))
    (game : ∀ w ∈ tightTable, w.lo ≤ q → q ≤ w.hi →
      RateAudit.Evidence q p w ((a w).raw w)) :
    p ≤ q * (Flex.tighter/2^127) :=
  RateAudit.close q low high p (fun w => (a w).raw w)
    (fun w hw => verified hw (costs w hw)) game
#print axioms rowsCover
#print axioms verified
#print axioms close
end
end Short2755.Primary.Grid.Join.CoverageSplit
