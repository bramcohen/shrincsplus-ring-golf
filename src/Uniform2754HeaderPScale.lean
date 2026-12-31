import Uniform2754HeaderPWindows
namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable {I J : Type} [Fintype I] [Fintype J] (μ : Law I) (x : J → I → ℚ)
def liftScore (P : _root_.Alias29.U2754.DigestP.Point) (j : J) (i : I) := ratio P * x j i
omit [Fintype I] [Fintype J] in
theorem sum_scale (P : _root_.Alias29.U2754.DigestP.Point) :
  μ.ev (sumAt (liftScore x P)) = ratio P * μ.ev (sumAt x) := by
 unfold sumAt liftScore
 simp only [←mul_sum,RootGame.mul]
variable [DecidableEq J]
theorem pair_scale (P : _root_.Alias29.U2754.DigestP.Point) :
  pairs μ (liftScore x P) = ratio P^2 * pairs μ x := by
 unfold pairs liftScore
 rw [mul_sum]
 apply sum_congr rfl
 intro j _
 rw [mul_sum]
 apply sum_congr rfl
 intro k _
 split
 · rw [mul_zero]
 rw [←RootGame.mul]
 congr 1
 funext i
 ring
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
