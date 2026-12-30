import Uniform2752ReaderTags

/-! A count test local to one source key. Empty fibres need no special
case and each prepared tag can use its own atom law. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
open CellChoice.Build KeyTail Final2754 Final2754P.Interval
open _root_.Uniform2752.Reader.Prep

variable {A Y : Type} [Fintype Y] [DecidableEq Y]
    (ids : Finset A) (obs : A → Y) (charge : A → ℝ≥0∞)

theorem fibre_bill (law : ProbComp Y) (bill : Y → ℝ≥0∞) (mass : ℝ≥0∞)
    (count : ∀ y, ((ids.filter fun i => obs i = y).card : ℝ≥0∞) ≤ mass * Pr[= y | law])
    (pay : ∀ i ∈ ids, charge i ≤ bill (obs i)) :
    ∑ i ∈ ids, charge i ≤ mass * expectedValue law bill := by
  rw [← sum_fiberwise (s := ids) (g := obs), expectedValue_def, tsum_fintype, mul_sum]
  refine sum_le_sum fun y _ => ?_
  refine le_trans (b := ∑ _i ∈ ids.filter (fun i => obs i = y), bill y) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    obtain ⟨mem, eq⟩ := mem_filter.mp hi
    exact (pay i mem).trans_eq (congrArg bill eq)
  rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul' (count y) le_rfl

variable {K Z : Type} [Fintype Z] [DecidableEq K]
    (F : K → Failures) (T : Tags K Z) (k : K)
    (tag : A → Option T.B) (cost : T.B → ℝ≥0∞)

theorem fibre_price
    (idle : ¬usable (F k) → ∀ i ∈ ids, charge i ≤ 1)
    (none : usable (F k) → ∀ i ∈ ids, tag i ≠ Option.none)
    (active : usable (F k) → ∀ b, (∑ i ∈ ids.filter (fun i => tag i = some b), charge i) ≤
      (ids.card : ℝ≥0∞) * (castQ ((T.xi k).wt (some b)) * cost b)) :
    ∑ i ∈ ids, charge i ≤ (ids.card : ℝ≥0∞) * T.amount (fun k => usable (F k)) cost k := by
  by_cases h : usable (F k)
  · have empty : ids.filter (fun i => tag i = Option.none) = ∅ :=
      filter_eq_empty_iff.mpr (none h)
    rw [Tags.amount, if_pos h, mul_sum, ← sum_fiberwise (s := ids) (g := tag),
      Fintype.sum_option, empty, sum_empty, zero_add]
    exact sum_le_sum fun b _ => active h b
  rw [Tags.amount, if_neg h]
  simpa only [sum_const, nsmul_eq_mul] using
    (sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) (idle h))

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
