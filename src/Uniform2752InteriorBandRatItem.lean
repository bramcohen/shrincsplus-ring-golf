import Uniform2752InteriorBandItemBound
import Uniform2752InteriorBandFeeTotal

/-! Restore the rational price of each term after the integer
comparison with its bucket. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
open Uniform2752InteriorBandTariff Grid Parts
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

def ratio (K : Consts) (v j : List ℕ) : ℚ :=
  (↑(prodAt K.shape j * prodAt v j) : ℚ) /
    (K.common ^ j.length * (K.weight * K.unit^4) : ℚ)

theorem rational_bound (K : Consts) (v x : List ℕ) (t : Pair) (J : List ℕ)
    (dvd : Divides K) (up : ∀ i, v.getD i 0 ≤ x.getD (K.groups.getD i 0) 0)
    (pd : 0 < K.unit) (pw : 0 < K.weight) (pm : 0 < K.common)
    (len : t.1.length ≤ 4) (ord : t.1.Pairwise (· ≤ ·)) (ok : regular t.1)
    (vj : regular J) (ne : J ≠ []) (le : vector J ≤ vector t.1) :
    (ways (peak (vector t.1)) (vector t.1) (vector J) : ℚ) *
      ((t.2 : ℚ) / K.weight * units (Fees.price K.unit v) (vector t.1)) ≤
      ratio K v (J.map code) * contribution K x (J.map code) t := by
  have h := integer_bound K v x t J dvd up ord ok vj ne le
  rw [Fees.scale_fee K.unit K.weight t.2 _ t.1.length _ pd pw len,
    Fees.scaled K.unit v t.1 pd ok,ratio,List.length_map,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [← Nat.cast_mul _ (contribution K x (J.map code) t)]
  refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr h)
  push_cast
  field_simp

#print axioms rational_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Transform
