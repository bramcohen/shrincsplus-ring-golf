import Alias29ColumnLaw

/-! UNTESTED. `projected` traced through `cell`, `score`, `rootCost` and `cost`: every step is an average of rewards, so a pointwise inequality between two rewards
lifts to the payoff with no positivity hypothesis; positivity (`projNN`) is only needed to read the payoff as a nonnegative extended real. The weighting is the
plain uniform mean over the fibre, a nonnegative weight, so no signed-weight obstruction arises. -/
namespace Short2755.Primary.RootGame.Alias29.Column
open Finset ShrincsGolfCandidate.CodeW
open _root_.Alias29.Shortage (Ans)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

/-- UNTESTED. The uniform mean is monotone. -/
theorem umean_mono' {A : Type*} [Fintype A] {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : umean A f ≤ umean A g := by
  unfold umean
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => h a) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- UNTESTED. The fibre average `cost` is monotone. -/
theorem cost_mono {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (π : A → B) (f g : A → ℚ)
    (h : ∀ a, f a ≤ g a) (b : B) : cost π f b ≤ cost π g b := by
  unfold cost
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun a _ => h a) (inv_nonneg.mpr (Nat.cast_nonneg _))

variable {J : Type} [Fintype J] (p : Policy J) (f g : (J → Ans) → Ans → ℚ)

/-- UNTESTED. `rootCost` is monotone in the reward. -/
theorem rootCost_mono (h : ∀ x y, f x y ≤ g x y) (x : J → Ans) : rootCost f x ≤ rootCost g x := by
  unfold rootCost
  exact umean_mono' fun r => cost_mono reduce (f x) (g x) (h x) r

/-- UNTESTED. `score` is monotone in the reward. -/
theorem score_mono (h : ∀ x y, f x y ≤ g x y) (z : Table J) : score f z ≤ score g z := by
  unfold score
  exact cost_mono (map decode) (rootCost f) (rootCost g) (rootCost_mono f g h) z

/-- UNTESTED. The projected payoff is monotone in the reward, with no positivity hypothesis. -/
theorem projected_mono (h : ∀ x y, f x y ≤ g x y) (z : Table J) (u : ℕ) (s : Fin 5) :
    projected p f z u s ≤ projected p g z u s := by
  unfold projected cell
  split
  · exact le_rfl
  · dsimp only
    split
    · exact score_mono f g h _
    · exact le_rfl

#print axioms projected_mono
end
end Short2755.Primary.RootGame.Alias29.Column
