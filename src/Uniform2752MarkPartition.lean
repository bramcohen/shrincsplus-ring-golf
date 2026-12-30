import HonestPointwise
import Uniform2752DigestCensus

/-! Partition the eligible key event by the mark. These statements are
independent of the signing image. See Uniform2752GiveUpMarks. -/
namespace Uniform2752.GiveUp.Marks
open ShrincsGolf OracleComp OracleComp.EvalDist
open Alias29.Contest
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false

/-- Pointwise transport between two hash programs. -/
theorem pr_le_pointwise {α β : Type} (p : OracleComp HashSpec α) (q : OracleComp HashSpec β)
    (e : α → Prop) (f : β → Prop)
    (step : ∀ h : Hash, e (evalWithAnswerFn h p) → f (evalWithAnswerFn h q)) :
    Pr[e | withRandomOracle p] ≤ Pr[f | withRandomOracle q] := by
  let D := footprint (liftM p : OracleComp World α) ∪ footprint (liftM q : OracleComp World β)
  rw [← probEvent_evalSPMF (withRandomOracle p), ← probEvent_evalSPMF (withRandomOracle q),
    withRandomOracle_eager _ D Finset.subset_union_left,
    withRandomOracle_eager _ D Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map]
  apply probEvent_mono
  intro g _
  exact step (extend D ∅ g)

/-- Splitting an event by the value of a function. -/
theorem tsum_partition {α μT : Type} (d : ProbComp α) (E : α → Prop) (g : α → μT) :
    ∑' μ : μT, Pr[fun x => E x ∧ g x = μ | d] = Pr[E | d] := by
  classical
  rw [probEvent_eq_tsum_indicator d E]
  simp_rw [probEvent_eq_tsum_indicator d (fun x => E x ∧ g x = _)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  by_cases hE : E x
  · have hx : x ∈ ({y | E y} : Set α) := hE
    rw [tsum_eq_single (g x), Set.indicator_of_mem hx,
      Set.indicator_of_mem (show x ∈ ({y | E y ∧ g y = g x} : Set α) from ⟨hE, rfl⟩)]
    intro μ hμ
    exact Set.indicator_of_notMem (show x ∉ ({y | E y ∧ g y = μ} : Set α) from
      fun h => hμ h.2.symm) _
  · have hx : x ∉ ({y | E y} : Set α) := hE
    rw [Set.indicator_of_notMem hx]
    exact (tsum_congr fun μ => Set.indicator_of_notMem
      (show x ∉ ({y | E y ∧ g y = μ} : Set α) from fun h => hE h.1) _).trans tsum_zero

variable {Y : Type}

/-- The key event restricted to mark `μ`. -/
def lostMu (lost : OracleComp HashSpec Bool) (K : OracleComp HashSpec Y)
    (μOf : Y → Digest.Mark) (μ : Digest.Mark) : OracleComp HashSpec Bool := do
  let l ← lost
  let y ← K
  pure (l || decide (μOf y ≠ μ))

theorem eval_lostMu (lost : OracleComp HashSpec Bool) (K : OracleComp HashSpec Y)
    (μOf : Y → Digest.Mark) (μ : Digest.Mark) (h : Hash) :
    evalWithAnswerFn h (lostMu lost K μOf μ) =
      (evalWithAnswerFn h lost || decide (μOf (evalWithAnswerFn h K) ≠ μ)) := by
  simp [lostMu, evalWithAnswerFn_bind]

/-- Step 1: the partition by the mark value. -/
theorem joint_le_tsum {α : Type} (lost : OracleComp HashSpec Bool) (K : OracleComp HashSpec Y)
    (μOf : Y → Digest.Mark) (run : OracleComp HashSpec α) (bad : α → Prop) :
    Pr[fun z => z.1 = false ∧ bad z.2 | withRandomOracle (withKeyEvent lost run)] ≤
      ∑' μ : Digest.Mark, Pr[fun z => z.1 = false ∧ bad z.2 |
        withRandomOracle (withKeyEvent (lostMu lost K μOf μ) run)] := by
  let P : OracleComp HashSpec (Bool × Y × α) := do
    let l ← lost
    let y ← K
    let r ← run
    pure (l, y, r)
  have hP : ∀ h : Hash, evalWithAnswerFn h P =
      (evalWithAnswerFn h lost, evalWithAnswerFn h K, evalWithAnswerFn h run) := by
    intro h; simp [P, evalWithAnswerFn_bind]
  have hW : ∀ (l : OracleComp HashSpec Bool) (h : Hash), evalWithAnswerFn h (withKeyEvent l run) =
      (evalWithAnswerFn h l, evalWithAnswerFn h run) := by
    intro l h; simp [withKeyEvent, evalWithAnswerFn_bind]
  calc Pr[fun z => z.1 = false ∧ bad z.2 | withRandomOracle (withKeyEvent lost run)]
      ≤ Pr[fun x => x.1 = false ∧ bad x.2.2 | withRandomOracle P] :=
        pr_le_pointwise _ _ _ _ fun h e => by rw [hW] at e; rw [hP]; exact e
    _ = ∑' μ : Digest.Mark, Pr[fun x => (x.1 = false ∧ bad x.2.2) ∧ μOf x.2.1 = μ |
          withRandomOracle P] := (tsum_partition _ _ _).symm
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun μ => pr_le_pointwise _ _ _ _ fun h e => ?_
        rw [hP] at e
        rw [hW, eval_lostMu]
        obtain ⟨⟨hl, hb⟩, hm⟩ := e
        simp only at hl hb hm
        simp [hl, hm, hb]

/-- Step 4: the masses of the pieces sum to at most one. -/
theorem tsum_good_le_one (lost : OracleComp HashSpec Bool) (K : OracleComp HashSpec Y)
    (μOf : Y → Digest.Mark) :
    ∑' μ : Digest.Mark, Pr[fun b => b = false | withRandomOracle (lostMu lost K μOf μ)] ≤ 1 := by
  let Q : OracleComp HashSpec (Bool × Y) := do
    let l ← lost
    let y ← K
    pure (l, y)
  have hQ : ∀ h : Hash, evalWithAnswerFn h Q = (evalWithAnswerFn h lost, evalWithAnswerFn h K) := by
    intro h; simp [Q, evalWithAnswerFn_bind]
  calc ∑' μ : Digest.Mark, Pr[fun b => b = false | withRandomOracle (lostMu lost K μOf μ)]
      ≤ ∑' μ : Digest.Mark, Pr[fun x => x.1 = false ∧ μOf x.2 = μ | withRandomOracle Q] := by
        refine ENNReal.tsum_le_tsum fun μ => pr_le_pointwise _ _ _ _ fun h e => ?_
        rw [eval_lostMu] at e
        rw [hQ]
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not] at e
        exact e
    _ = Pr[fun x => x.1 = false | withRandomOracle Q] := tsum_partition _ _ _
    _ ≤ 1 := probEvent_le_one

#print axioms pr_le_pointwise
#print axioms tsum_partition
#print axioms eval_lostMu
#print axioms joint_le_tsum
#print axioms tsum_good_le_one
end
end Uniform2752.GiveUp.Marks
