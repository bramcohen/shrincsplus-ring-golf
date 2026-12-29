import Uniform2752InteriorBandPriceSpec
import Uniform2752InteriorBandRoundPrice

/-! The rounded cost pays the integer fee plus both singletons.
Each singleton rate separately covers the selected-site case. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandValue Uniform2752InteriorBandPrice
set_option autoImplicit false

variable (K : Consts) (T : Tariff) (y : List ℕ)

def H : ℚ := ((Uniform2752InteriorBandPrice.price K T y).2 : ℚ) / K.cost

def alpha (i : ℕ) : ℚ :=
  ((Uniform2752InteriorBandPrice.price K T y).1.getD i 0 : ℚ) / K.alpha

theorem charged (w : 0 < K.weight) (d : 0 < K.unit) (l : 0 < K.cost) :
    (numerator K T y : ℚ) / (K.weight * (K.unit : ℚ)^4) ≤ H K T y := by
  rw [H,result]
  exact charge_round _ _ _ _ w d l

theorem singleton_price (w : 0 < K.weight) (d : 0 < K.unit) (l : 0 < K.cost)
    (a : 0 < K.alpha) (h : 0 < numerator K T y) (len : 2 ≤ y.length)
    {i : ℕ} (hi : i < 2) :
    (y.getD i 0 : ℚ) / K.unit ≤ H K T y * alpha K T y i := by
  rw [alpha,direct_at K T y len i hi,directRate]
  exact (donor_round _ _ _ _ _ h w d a).trans
    (mul_le_mul_of_nonneg_right (charged K T y w d l) (by positivity))

theorem plain (w : 0 < K.weight) (d : 0 < K.unit) (l : 0 < K.cost) :
    (y.getD 0 0 : ℚ) / K.unit + (y.getD 1 0 : ℚ) / K.unit +
      (sumFees (y.drop 2) T : ℚ) / (12*K.weight*K.unit^4) ≤ H K T y := by
  refine le_trans ?_ (charged K T y w d l)
  let n := sumFees (y.drop 2) T
  have up := round_up n 12 (by decide)
  rw [numerator,Nat.cast_add]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_le_add up le_rfl) (by positivity))
  unfold n
  push_cast
  field_simp
  ring

#print axioms plain
#print axioms singleton_price
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
