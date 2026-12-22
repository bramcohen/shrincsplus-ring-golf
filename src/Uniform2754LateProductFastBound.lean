import Uniform2754LateProductFastPack

/-! The two upward roundings leave the full block cost bounded by the
extracted 212-bit fixed point value. -/
namespace Uniform2754.LateProduct.Fast
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024

def future (X P : ℕ) (C : Bool → ℕ) (j r : ℕ) : ℚ :=
  let s := r/4
  let o := decide (r%4 ≥ 2)
  (read (C o) s : ℚ)/2^212 * (((X:ℚ)/2^22)^(j-s) *
    (if r%2 = 0 then 1 else (P:ℚ)/2^22))

private theorem up_bound (x s : ℕ) :
    (x:ℚ)/2^s ≤ up x s := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast up_le x s

theorem lane_le (X P : ℕ) (C : Bool → ℕ) (j r : ℕ) :
    future X P C j r * 2^276 ≤ lane X P C j r := by
  simp only [future, lane, Nat.shiftLeft_eq]
  split
  · refine le_trans ?_ (up_bound _ _)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul, div_pow]
    field_simp
    norm_num
  · refine le_trans ?_ (up_bound _ _)
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul, div_pow, pow_succ]
    field_simp
    norm_num

private theorem per_lane (v z f den : ℕ) (y : ℚ) (hy : 0 ≤ y)
    (hv : f*2^304 ≤ v*den) (hz : y*2^276 ≤ z) :
    f*y*2^580 ≤ ((v*z:ℕ):ℚ)*den := by
  have hm : (f:ℚ)*2^304 ≤ (v:ℚ)*den := by exact_mod_cast hv
  have a := mul_le_mul hm hz (by positivity) (by positivity)
  rw [Nat.cast_mul]
  rw [show 580 = 304+276 by rfl, pow_add, mul_mul_mul_comm (f:ℚ) y (2^304) (2^276),
    mul_right_comm (v:ℚ) (z:ℚ) (den:ℚ)]
  exact a

theorem split_cost {u b k d e A X P : ℕ} {i : Bool} {C : Bool → ℕ}
    (ha : RateOK u b k d i A) (h : k+d ≤ 28) (fit : fits X P C (k+d) = true)
    (he : e < d+1) :
    (∑ r ∈ range (4*(k+d+1)),
      (count u b k d e i r:ℚ) * future X P C (k+d) r) / Dot.unit b (k+d) ≤
        (entry A X P C (k+d) e : ℚ) / 2^212 := by
  let L := 4*(k+d+1)
  let z := fun r => read A (e*L+(L-1-r)) * lane X P C (k+d) r
  let D := Dot.unit b (k+d)
  have hd : 0 < D := by unfold D Dot.unit Alias29.FastRows.radix; split_ifs <;> positivity
  have total : (∑ r ∈ range L, (count u b k d e i r:ℚ) * future X P C (k+d) r) * 2^580 ≤
      ((∑ r ∈ range L, z r : ℕ):ℚ) * D := by
    rw [sum_mul, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro r hr
    exact per_lane _ _ _ _ _ (by unfold future; split <;> positivity)
      (ha.2 e he r (mem_range.mp hr)).2 (lane_le X P C (k+d) r)
  have last : ((∑ r ∈ range L, z r : ℕ):ℚ) ≤
      (entry A X P C (k+d) e : ℚ) * 2^368 := by
    rw [entry_eq ha h fit he]
    exact_mod_cast up_le (∑ r ∈ range L, z r) 368
  rw [div_le_div_iff₀ (show (0:ℚ) < D by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < 2^368 by positivity)
  rw [mul_assoc, ← pow_add, mul_right_comm _ (D:ℚ) _]
  exact total.trans (mul_le_mul_of_nonneg_right last (by positivity))

#print axioms split_cost
end Uniform2754.LateProduct.Fast
