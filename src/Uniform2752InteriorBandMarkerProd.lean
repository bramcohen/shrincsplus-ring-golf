import Uniform2752InteriorBandRoundedCost
import Uniform2752InteriorBandFeeSum

/-! Each rounded marker rate pays its own factor. This
comparison also holds for prescriptions with repetitions. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandPrice
set_option autoImplicit false

theorem markers (K : Consts) (T : Tariff) (y j : List ℕ)
    (len : y.length = 10) (shape : K.shape.length = 8)
    (p : 0 < K.prices) (a : 0 < K.alpha) (valid : ∀ i ∈ j, i < 8) :
    (↑(prodAt K.shape j * prodAt (y.drop 2) j) : ℚ) *
      ((multiplier K T y : ℚ) / (K.alpha * (K.prices : ℚ)))^j.length ≤
      (j.map fun i => alpha K T y (2+i)).prod := by
  simp only [prod_at]
  induction j with
  | nil => simp
  | cons i j ih =>
    have one : (↑(K.shape.getD i 0 * (y.drop 2).getD i 0) : ℚ) *
        ((multiplier K T y : ℚ) / (K.alpha * (K.prices : ℚ))) ≤ alpha K T y (2+i) := by
      rw [alpha,marker_at K T y len shape i (valid i (by simp)),← mul_div_assoc]
      exact marker_round _ _ _ _ p a
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    refine le_trans (le_of_eq ?_) (mul_le_mul one (ih (fun k hk => valid k (by simp [hk])))
      (by positivity) (by unfold alpha; positivity))
    push_cast
    ring

#print axioms markers
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
