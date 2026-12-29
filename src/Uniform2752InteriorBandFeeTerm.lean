import Uniform2752InteriorBandScaled
import Uniform2752InteriorBandProdFactor
import Uniform2752InteriorBandFeeList

/-! The integer line for the empty prescription covers the
corresponding rational charge at the common denominator. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandTariff Grid Parts
open Uniform2752InteriorBandPrice (prodAt)
set_option autoImplicit false

theorem empty_mult (xs : List ℕ) (ord : xs.Pairwise (· ≤ ·)) (ok : regular xs) :
    ((parts xs).head?.map Prod.snd).getD 0 = ways (peak (vector xs)) (vector xs) 0 := by
  have z : lift 0 = fun _ => 0 := by funext b; simp [lift]
  rw [Parts.head,← extension_product xs ord ok 0,z]
  rfl

theorem scale_fee (D u v w n : ℕ) (p : ℚ) (pos : 0 < D) (hu : 0 < u) (le : n ≤ 4) :
    (w : ℚ) * (v / (u : ℚ) * p) =
      12 * (v * (D : ℚ)^(4-n) * w) * ((D : ℚ)^n * p) / (12*u*D^4) := by
  have h : (D : ℚ)^(4-n) * D^n = (D : ℚ)^4 := by rw [← pow_add,Nat.sub_add_cancel le]
  have dp : (D : ℚ) ≠ 0 := by positivity
  have up : (u : ℚ) ≠ 0 := by positivity
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = 12 * v * w * p * (D : ℚ)^4 := by field_simp
    _ = _ := by rw [← h]; ring

theorem term_bound (D u : ℕ) (v : List ℕ) (t : Raw)
    (pos : 0 < D) (hu : 0 < u) (le : t.1.length ≤ 4)
    (ord : t.1.Pairwise (· ≤ ·)) (ok : regular t.1) :
    (ways (peak (vector t.1)) (vector t.1) 0 : ℚ) *
      ((t.2 : ℚ) / u * units (price D v) (vector t.1)) ≤
      (amount D v t : ℚ) / (12*u*D^4) := by
  rw [scale_fee D u t.2 _ t.1.length _ pos hu le,scaled D v t.1 pos ok,
    ← empty_mult t.1 ord ok]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := amount_ge D v t le
  unfold multiplicity at h
  exact_mod_cast h

#print axioms term_bound
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
