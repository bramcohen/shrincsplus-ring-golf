import Uniform2754WorkerClassEightWideValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide
open Finset
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1500000

theorem count_step (n : ℕ) (l r : ℤ) :
    count (n+1) l r = ∑ i ∈ range 11, if legal l r i then count n r (right r i) else 0 := by
  rw [count, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem cap (n : ℕ) (l r : ℤ) : count n l r ≤ 11^n := by
  induction n generalizing l r with
  | zero => rw [count]; split <;> simp
  | succ n ih =>
    rw [count_step]
    refine le_trans (b := ∑ _i ∈ range 11, 11^n) (sum_le_sum ?_) ?_
    · intro i _
      split
      · exact ih _ _
      exact Nat.zero_le _
    simp [pow_succ, mul_comm]

def packed (l r : ℤ) (n : ℕ) := ∑ m ∈ range n, count m l r * radix^m

theorem bounded (l r : ℤ) (n : ℕ) (hn : n ≤ 80) : packed l r n < radix^n := by
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    have h := ih (by omega)
    have hc : count n l r < radix :=
      (cap n l r).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 11)
        (show n ≤ 79 by omega)).trans_lt (by decide +kernel))
    unfold packed at *
    rw [sum_range_succ, pow_succ']
    nlinarith [Nat.mul_le_mul_right (radix^n) (show count n l r + 1 ≤ radix from hc)]

theorem low (l r : ℤ) (n N : ℕ) (hn : n ≤ 80) (le : n ≤ N) :
    packed l r N % radix^n = packed l r n := by
  induction N, le using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (bounded _ _ _ hn)
  | succ N hN ih =>
    have d : radix^n ∣ count N l r * radix^N := dvd_mul_of_dvd_right (pow_dvd_pow radix hN) _
    rw [packed,sum_range_succ,Nat.add_mod,Nat.mod_eq_zero_of_dvd d,add_zero,Nat.mod_mod]
    exact ih

def digit (v m : ℕ) := v % radix^(m+1) / radix^m

theorem decode (l r : ℤ) (m : ℕ) (hm : m ≤ 79) :
    digit (packed l r 80) m = count m l r := by
  have a := bounded l r m (by omega)
  unfold packed at a
  rw [digit,low l r (m+1) 80 (by omega) (by omega),packed,sum_range_succ,
    Nat.add_mul_div_right _ _ (pow_pos (by decide : 0 < radix) _),
    Nat.div_eq_of_lt a,zero_add]

theorem recurrence (l r : ℤ) (n : ℕ) :
    packed l r (n+1) = (if r=width 11 then 1 else 0) +
      radix * ∑ i ∈ range 11, if legal l r i then packed r (right r i) n else 0 := by
  unfold packed
  rw [sum_range_succ',add_comm]
  congr 1
  · simp [count]
  simp_rw [count_step, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : legal l r i
  · simp only [e,if_true,mul_sum,pow_succ]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp [e]

theorem levels_eq (f : ℕ → ℕ) : levels f = ∑ i ∈ range 11, f i := by
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rw [show List.range 11 = [0,1,2,3,4,5,6,7,8,9,10] by decide]
  simp only [levels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

theorem lookup_eq (r : ℤ) (f : ℤ → ℕ) : lookup r f = f r := by
  cases r with
  | ofNat n => cases n <;> rfl
  | negSucc => rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide
