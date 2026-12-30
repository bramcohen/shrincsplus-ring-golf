import HeavyRouteFee2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

-- Adapted from LateCount.Wide, with the first digit at positive length.
def radix : ℕ := 2^160
def fits (h : ℕ) (F : ℕ → ℕ) := h ≤ 9 ∧ ∀ i < h, F i ≤ 512
variable {h : ℕ} {F : ℕ → ℕ}

theorem cap (ok : fits h F) (m : ℕ) (l r : ℤ) : fee h F m l r ≤ 512*9^(m+1) := by
  induction m generalizing l r with
  | zero =>
    rw [fee]
    refine le_trans (b := ∑ _i ∈ range h, 512) (sum_le_sum ?_) ?_
    · intro i hi
      split_ifs <;> first | exact ok.2 i (mem_range.mp hi) | exact Nat.zero_le _
    · simp only [sum_const,card_range,smul_eq_mul]
      have := ok.1
      omega
  | succ m ih =>
    rw [fee]
    refine le_trans (b := ∑ _i ∈ range h, 512*9^(m+1)) (sum_le_sum ?_) ?_
    · intro i _
      split
      · exact ih _ _
      exact Nat.zero_le _
    · rw [sum_const,card_range,smul_eq_mul,mul_comm h,pow_succ _ (m+1),← mul_assoc 512 _ 9]
      exact Nat.mul_le_mul_left _ ok.1

def series (h : ℕ) (F : ℕ → ℕ) (l r : ℤ) (n : ℕ) :=
  ∑ m ∈ range n, fee h F m l r * radix^m

theorem bounded (ok : fits h F) (l r : ℤ) (n : ℕ) (hn : n ≤ 45) :
    series h F l r n < radix^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have a := ih (by omega)
    have b : fee h F n l r < radix :=
      (cap ok n l r).trans_lt ((Nat.mul_le_mul_left 512
        (Nat.pow_le_pow_right (by decide : 0 < 9) hn)).trans_lt (by decide +kernel))
    unfold series at *
    rw [sum_range_succ,pow_succ']
    nlinarith [Nat.mul_le_mul_right (radix^n) (show fee h F n l r + 1 ≤ radix from b)]

theorem low (ok : fits h F) (l r : ℤ) (n N : ℕ) (hn : n ≤ 45) (le : n ≤ N) :
    series h F l r N % radix^n = series h F l r n := by
  induction N, le using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (bounded ok _ _ _ hn)
  | succ N hN ih =>
    have d : radix^n ∣ fee h F N l r * radix^N := dvd_mul_of_dvd_right (pow_dvd_pow radix hN) _
    rw [series,sum_range_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,add_zero,Nat.mod_mod]
    exact ih

def digit (v m : ℕ) := v % radix^(m+1) / radix^m

theorem decode (ok : fits h F) (l r : ℤ) (m : ℕ) (hm : m < 45) :
    digit (series h F l r 45) m = fee h F m l r := by
  have a := bounded ok l r m (by omega)
  unfold series at a
  rw [digit,low ok l r (m+1) 45 hm hm,series,sum_range_succ,
    Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < radix) _),
    Nat.div_eq_of_lt a,zero_add]

#print axioms cap
#print axioms bounded
#print axioms low
#print axioms decode
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
