import HeavyDigitRuns2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

open Reentry.Partial

def num44 (i r : ℕ) :=
  if i+r ≤ 4 then invoice i r * 1020^(4-(i+r)) else 0

theorem num44_bound (i r : ℕ) : num44 i r ≤ 2^57 := by
  by_cases h : i+r ≤ 4
  · have a : i ≤ 4 := by omega
    have b : r ≤ 4 := by omega
    interval_cases i <;> interval_cases r <;> decide +kernel
  · simp [num44,h]

theorem num44_eq (i r : ℕ) :
    (num44 i r : ℚ) = ((1020^5 : ℕ) : ℚ) * Close.countPay i r := by
  by_cases h : i+r ≤ 4
  · rw [num44,if_pos h,Close.countPay,if_pos h,merged,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,eq_div_iff (by positivity)]
    rw [mul_assoc,← pow_add,show 4-(i+r)+(1+i+r)=5 by omega,mul_comm]
  · simp [num44,Close.countPay,h]

def base44 (n : ℕ) := 2^57 * 4096^n + 1

def center44 (j : ℕ) : Mix := ⟨2048,0,2048 / 2^(44-(j+1))⟩
def recent44 : Mix := ⟨2052,16,4⟩
def old44 : Mix := ⟨2049,1,1⟩

theorem center44_spec (j : ℕ) (lo : 40 ≤ j) (hi : j < 44) :
    (center44 j).small ∧ (center44 j).lane = ⟨1,1/(2:ℚ)^(44-(j+1)),0⟩ := by
  interval_cases j <;> constructor
  all_goals first | (unfold Mix.small center44; decide +kernel) | (unfold center44 Mix.lane; congr 1 <;> norm_num)

def read44 (j n a c i : ℕ) :=
  let B := base44 n
  let y := powers B (n+2) (center44 j) recent44 old44 n a c * table B (n+2) num44
  (digit B y (index (n+2) i 0) : ℚ) / (((1020^5 : ℕ) : ℚ)*2048^n)

theorem read44_eq {j n a c : ℕ} (lo : 40 ≤ j) (hi : j < 44)
    (ca : c ≤ a) (an : a ≤ n) (i : ℕ) (ii : i ≤ 1) :
    applyLanes id Close.countPay (group44 j n a c) i 0 = read44 j n a c i := by
  have fit : 2^57*4096^n < base44 n := Nat.lt_succ_self _
  have pos : 2^57 < base44 n := lt_of_le_of_lt
    (Nat.le_mul_of_pos_right _ (by positivity)) fit
  have hr : recent44.lane = ⟨1+4/2048,4/2048,16/2048⟩ := by
    unfold recent44 Mix.lane
    congr 1 <;> norm_num
  have ho : old44.lane = ⟨1+1/2048,1/2048,1/2048⟩ := by
    unfold old44 Mix.lane
    congr 1 <;> norm_num
  obtain ⟨hc,ec⟩ := center44_spec j lo hi
  have h := group_digit (center44 j) recent44 old44 hc
    (by unfold Mix.small recent44; decide) (by unfold Mix.small old44; decide)
    ca an fit (by decide : 0 < 1020^5) (table_bound (n+2) pos num44_bound)
    (table_rep (F := Close.countPay) pos num44_bound (fun i r _ => num44_eq i r)) i ii
  rw [hr,ho,ec] at h
  exact h

#print axioms num44_bound
#print axioms num44_eq
#print axioms center44_spec
#print axioms read44_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
