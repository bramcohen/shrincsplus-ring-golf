import Uniform2754ChainWarmProofTraceShadowCheckY

namespace WarmCore.Intake.Shadow.AgePoly
open Finset
set_option exponentiation.threshold 2048

variable {σ : Type} (src : ℕ → ℕ → σ) (A : σ → ℕ → ℕ)

theorem checkY (early : Bool) {a b U m M N base B : ℕ} (hB : 2^1024 ≤ B)
    (ha : 0 < a) (ha' : a ≤ 2048) (hb : b ≤ 2048)
    (hu : base+U ≤ N) (hn : N ≤ 28) (hm : m ≤ M) (hM : M ≤ min 9 U)
    (S : ℚ) (hS : 0 < S) (y : ℕ) (hs : support src A early)
    (hw : ∀ c C d, A (src c C) d ≤ 2^440)
    (test : packet src A early a b U M B / B^m % B ≤
      (a^U * Nat.factorial 9) * y) :
    ageY N base src ((b : ℚ)/a) (fun x d => (A x d : ℚ)/S) U m ≤ (y : ℚ) / S := by
  refine compare (b := b) (B := B) ha hm hM N base src (fun x d => (A x d : ℚ)/S) (fun v => headWord src A early a b (U-v) B)
    (fun v => headMass src A early a b (U-v))
    (fun v => headDigit src A early a b (U-v)) S hS y ?_ ?_ ?_ test
  · intro v hv
    have e := plane_digit src A ha N base b (U-v) v (m-v) (by omega) S hs
    rw [Nat.sub_add_cancel (show v ≤ U by omega)] at e
    exact e
  · intro v hv
    cases early
    · exact dense_packed src A (lt_of_lt_of_le (Nat.two_pow_pos _) hB) a b (U-v) (m-v) (by omega)
    · exact single_packed src A (lt_of_lt_of_le (Nat.two_pow_pos _) hB) a b (U-v) (m-v)
  · apply lt_of_lt_of_le _ hB
    have bound (v : ℕ) (hv : v < M+1) :
        multiplier b v * headMass src A early a b (U-v) ≤
          2^118 * (20 * (2^440 * 2^392)) := by
      apply Nat.mul_le_mul (factor_mass (v := v) hb (by omega))
      cases early
      · exact dense_mass src A (D := U-v) ha' hb (by omega) hw
      · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide : 0 < 20))
        exact Nat.mul_le_mul (hw (U-v) 0 0) (pack_mass (c := U-v) (d := 0) (C := 0) ha' hb (by omega) (by omega))
    exact lt_of_le_of_lt ((bound_sum bound).trans
      (Nat.mul_le_mul_right _ (show M+1 ≤ 10 by omega))) (by decide +kernel)

#print axioms checkY
end WarmCore.Intake.Shadow.AgePoly
