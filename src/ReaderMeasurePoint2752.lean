import Uniform2752ReaderTagLaw

/-! The actual sampler's point probabilities in ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.TagLaw
open Finset OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Counter92 (redraw redraw_mean)
open Uniform2752.Reuse.Mask (avgKeys)
open scoped Classical ENNReal BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

theorem product_point {A B : Type} (x : ProbComp A) (y : ProbComp B) (a : A) (b : B) :
    Pr[= (a,b) | avgKeys x y] = Pr[= a | x] * Pr[= b | y] := by
  unfold avgKeys
  rw [probOutput_bind_eq_tsum,tsum_eq_single a]
  · rw [probOutput_bind_eq_tsum,tsum_eq_single b]
    · simp [probOutput_pure]
    · intro c hc
      simp [probOutput_pure,Ne.symm hc]
  · intro c hc
    rw [probOutput_bind_eq_tsum]
    simp [probOutput_pure,Ne.symm hc]

theorem redraw_point {A B : Type} [Fintype A] [DecidableEq B] (f : A → B)
    (h : (univ.image f).Nonempty) (a : A) :
    Pr[= a | redraw f h (fun x => pure x)] =
      ENNReal.ofReal ((1 / (Root.fibre f a : ℚ) / Root.layouts f : ℚ) : ℝ) := by
  let v : A → ℚ := fun x => if x = a then 1 else 0
  let pay : A → ℝ≥0∞ := fun x => ENNReal.ofReal (v x : ℝ)
  have hx (x : ProbComp A) : expectedValue x pay = Pr[= a | x] := by
    rw [expectedValue_def,tsum_eq_single a]
    · simp [pay,v]
    · intro b hb
      simp [pay,v,hb]
  rw [← hx,redraw_mean f h (fun x => pure x) pay v
    (fun x => by unfold v; split <;> simp) (fun x => by rw [expectedValue_pure] <;> rfl)]
  have inner (u : B) :
      (𝔼 x ∈ univ.filter (fun x => f x = u), v x) =
        if f a = u then 1 / (Root.fibre f a : ℚ) else 0 := by
    rw [expect_eq_sum_div_card]
    by_cases e : f a = u
    · subst u
      simp [v,Root.fibre]
    · simp [v,e]
  simp_rw [inner]
  rw [expect_eq_sum_div_card]
  simp [Root.layouts]

#print axioms product_point
#print axioms redraw_point
end
end Uniform2752.Reader.Prep.TagLaw
