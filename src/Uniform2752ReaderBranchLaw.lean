import RootEarlyDraw

/-! The two completed branches need only be counted before applying
their common readout. Unused coordinates are summed out. -/
namespace Uniform2752.Reader.Branch
open Finset OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {X Z R H W : Type} [Fintype X] [Fintype Z] [Fintype R] [Fintype H] [Fintype W]
    (p : ProbComp ((X × R × H) ⊕ (Z × R × W)))
    (a : X → ℝ≥0∞) (b : Z → ℝ≥0∞) (idle : Z → Prop) [DecidablePred idle]
    (r : X → ProbComp R) (s : Z → ProbComp R)
    (q : X → ProbComp H) (u : Z → ProbComp W)

theorem expectation
    (liveLaw : ∀ x i j, Pr[= Sum.inl (x,i,j) | p] =
      a x * (Pr[= i | r x] * Pr[= j | q x]))
    (idleLaw : ∀ z i j, Pr[= Sum.inr (z,i,j) | p] =
      if idle z then b z * (Pr[= i | s z] * Pr[= j | u z]) else 0)
    (f : X → R → H → ℝ≥0∞) (g : Z → R → W → ℝ≥0∞) :
    expectedValue p (Sum.elim (fun v => f v.1 v.2.1 v.2.2) (fun v => g v.1 v.2.1 v.2.2)) =
      (∑ x, a x * expectedValue (r x) (fun i => expectedValue (q x) (f x i))) +
      ∑ z ∈ univ.filter idle, b z * expectedValue (s z) (fun i => expectedValue (u z) (g z i)) := by
  rw [expectedValue_def, tsum_fintype, Fintype.sum_sum_type]
  congr 1
  · simp only [Fintype.sum_prod_type, liveLaw, Sum.elim_inl, expectedValue_def, tsum_fintype,
      mul_assoc, mul_sum]
  · rw [Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : idle z <;> simp only [Fintype.sum_prod_type, idleLaw, hz, if_true, if_false,
      Sum.elim_inr, expectedValue_def, tsum_fintype, zero_mul, sum_const_zero, mul_assoc, mul_sum]

end
end Uniform2752.Reader.Branch
