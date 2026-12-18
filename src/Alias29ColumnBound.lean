import Alias29ColumnLaw
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable {J I : Type} [Fintype J] [Fintype I] (α : RateAudit.Law I) (p : I → Policy J)
variable (f : I → (J → Ans) → Ans → ℚ)
def originalAvg := α.ev fun i => realPay (p i) (f i)
def rectangleAvg := α.ev fun i => umean (Table J) fun z =>
  Alt131.Bucket.rectangle (projected (p i) (f i) z)
variable (hf : ∀ i x y, 0 ≤ f i x y)
include hf
theorem compare : originalAvg α p f ≤ rate^Fintype.card J * rho *
    (Primary.allowance * rectangleAvg α p f) := by
  unfold originalAvg rectangleAvg
  rw [← RootGame.mul,← RootGame.mul]
  apply RootGame.mono
  intro i
  refine (rawTransfer (p i) (f i) (hf i)).trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (pow_nonneg (by decide +kernel : 0 ≤ rate) _) (by decide +kernel : 0 ≤ rho)))
  rw [←umean_mul_left]
  apply umean_mono
  intro z
  rw [RootGame.quotient]
  exact Alt131.Bucket.dominate _ _ (projNN _ _ (hf i) z)
theorem finish {limit : ℚ} (n : Fintype.card J ≤ 21549) (pos : 0 ≤ limit)
    (bridge : Primary.allowance * rectangleAvg α p f + delta * limit ≤ limit) :
    originalAvg α p f ≤ limit := by
  apply (compare α p f hf).trans
  have t : Primary.allowance * rectangleAvg α p f ≤ (1-delta)*limit := by linarith only [bridge]
  refine (mul_le_mul_of_nonneg_left t (mul_nonneg (pow_nonneg (by decide +kernel : 0 ≤ rate) _)
    (by decide +kernel : 0 ≤ rho))).trans ?_
  rw [←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (scale n) pos).trans (one_mul limit).le
#print axioms finish
end
end Short2755.Primary.RootGame.Alias29.Column
