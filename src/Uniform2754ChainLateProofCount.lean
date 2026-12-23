import Uniform2754HighSourceEnumeration
import Uniform2754ChainLateProofCheck
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Cover Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def count (h n : ℕ) (l r : ℤ) := countAt 0 h h n l r

theorem step (a h b n : ℕ) (l r : ℤ) :
    countAt a h b (n+1) l r = ∑ i ∈ range b, if a ≤ i ∧ Cover.legal h l r i then
      countAt a h b n r (R h i (tile h r i).2) else 0 := by
  rw [countAt, ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem monotone (a h b n : ℕ) (l r : ℤ) (hb : b ≤ h) :
    countAt a h b n l r ≤ count h n l r := by
  unfold count
  induction n generalizing l r with
  | zero => simp [countAt]
  | succ n ih =>
    rw [step,step]
    refine le_trans ?_ (sum_le_sum_of_subset (range_mono hb))
    apply sum_le_sum
    intro i _
    split
    next ok =>
      rw [if_pos ⟨Nat.zero_le _,ok.2⟩]
      exact ih _ _
    exact Nat.zero_le _

theorem cap (h n : ℕ) (l r : ℤ) : count h n l r ≤ h^n := by
  induction n generalizing l r with
  | zero => simp [count,countAt]; split <;> simp
  | succ n ih =>
    unfold count
    rw [step]
    refine le_trans (b := ∑ _i ∈ range h, h^n) (sum_le_sum ?_) ?_
    · intro i _
      split
      · exact ih _ _
      exact Nat.zero_le _
    simp [pow_succ,mul_comm]

def packed (h : ℕ) (l r : ℤ) (n : ℕ) :=
  ∑ m ∈ range n, count h m l r * radix^m

theorem bounded (h : ℕ) (l r : ℤ) (n : ℕ) (hh : h ≤ 11) (hn : n ≤ 31) :
    packed h l r n < radix^n := by
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    have a := ih (by omega)
    have b : count h n l r < radix := by
      exact (cap h n l r).trans_lt ((Nat.pow_le_pow_left hh n).trans_lt
        ((Nat.pow_le_pow_right (by decide : 0 < 11) (show n ≤ 30 by omega)).trans_lt (by decide +kernel)))
    unfold packed at *
    rw [sum_range_succ,pow_succ']
    nlinarith [Nat.mul_le_mul_right (radix^n) (show count h n l r + 1 ≤ radix from b)]
theorem recurrence (h : ℕ) (l r : ℤ) (n : ℕ) :
    packed h l r (n+1) = (if r=size h then 1 else 0) +
      radix * ∑ i ∈ range h, if Cover.legal h l r i then
        packed h r (R h i (tile h r i).2) n else 0 := by
  unfold packed count
  rw [sum_range_succ',add_comm]
  congr 1
  · simp [countAt]
  simp_rw [step, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : Cover.legal h l r i
  · simp only [e,Nat.zero_le,true_and,if_true,mul_sum,pow_succ]
    refine sum_congr rfl fun j _ => ?_
    ring
  simp [e]
#print axioms bounded
#print axioms recurrence
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
