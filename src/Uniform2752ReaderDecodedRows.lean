import Uniform2754TransportBottomDriverOuterLift

/-! Uniform physical message rows with their decoded options. The equality
holds for any statistic, including an exterior-dependent honest test. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Projection
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 550
attribute [local irreducible] tab frame msg
variable (dec : BitVec 256 → Option Answer)

theorem uniform_rows (G : Rows → ℝ≥0∞) :
    expectedValue (joined dec) G = expectedValue (Counter92.uniform Rows) G := by
  apply expectedValue_congr
  intro x
  let f := fun y : Rows => if y = x then (1 : ℚ) else 0
  have nn : ∀ y, 0 ≤ f y := by intro y; unfold f; split <;> norm_num
  have e := (raw_ev dec f nn).trans (uniformMean f nn).symm
  have get (p : ProbComp Rows) :
      expectedValue p (fun y => ENNReal.ofReal (f y : ℝ)) = Pr[= x | p] := by
    rw [expectedValue_def, tsum_eq_single x]
    · simp [f]
    · intro y hy
      simp [f, hy]
  rwa [get, get] at e

theorem decoded_rows (G : Rows → DigTab → ℝ≥0∞) :
    (expectedValue (SF dec) fun fib => expectedValue (ST dec) fun H =>
      G (combined fib H) H) =
    expectedValue (Counter92.uniform Rows) (fun rows => G rows (rawH dec rows)) := by
  rw [← uniform_rows dec]
  simp only [joined, expectedValue_bind, expectedValue_pure]
  apply le_antisymm <;> apply expectedValue_mono_of_support <;> intro fib hf <;>
    apply expectedValue_mono_of_support <;> intro H ht <;> rw [decoded dec hf ht]

/-- In a mixture the decoder can depend on all fixed exterior data.
The physical word law is still independent of that exterior. -/
theorem rows_mixture {I : Type} (p : ProbComp I)
    (decoder : I → BitVec 256 → Option Answer) (G : I → Rows → ℝ≥0∞) :
    (expectedValue p fun i => expectedValue (SF (decoder i)) fun fib =>
      expectedValue (ST (decoder i)) fun H => G i (combined fib H)) =
    expectedValue p (fun i => expectedValue (Counter92.uniform Rows) (G i)) := by
  exact congrArg (expectedValue p)
    (funext fun i => decoded_rows (decoder i) (fun r _ => G i r))

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
