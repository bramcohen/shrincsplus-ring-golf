import Uniform2754ChainRepairGapPacketLabels
import Mathlib.Tactic

namespace Uniform2754.Packet.Grid

def left (a : Grid) (j x : ℕ) := (2*x-1)*a.half j

def rank (a : Grid) (j x : ℕ) := if x=0 then j else a.h+(a.left j x-1)

variable {a : Grid} {j x : ℕ}

theorem half_pos (a : Grid) (j : ℕ) : 0 < a.half j := by
  unfold half
  positivity

theorem left_pos (a : Grid) (j : ℕ) (hx : x ≠ 0) : 0 < a.left j x :=
  Nat.mul_pos (by omega) (a.half_pos j)

theorem rank_hi (a : Grid) (j : ℕ) (hx : x ≠ 0) :
    a.h ≤ a.rank j x ∧ a.rank j x-a.h+1 = a.left j x := by
  rw [rank,if_neg hx]
  have := a.left_pos j hx
  omega

theorem multiple (a : Grid) (j : ℕ) (hx : x ≠ 0) :
    a.left j x % (2*a.half j) = a.half j := by
  have eq : a.left j x = a.half j + (x-1)*(2*a.half j) := by
    rw [left,show 2*x-1 = 1+(x-1)*2 by omega,add_mul,one_mul,mul_assoc]
  rw [eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by have := a.half_pos j; omega)]

theorem divides {v e : ℕ} (h : v % (2*2^e) = 2^e) : 2^e ∣ v := by
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mul_left_mod v 2 (2^e),h,Nat.mod_self]

theorem unique_power {v e f : ℕ} (h : v % (2*2^e) = 2^e) (d : 2^f ∣ v) : f ≤ e := by
  by_contra! bad
  have eq : 2*2^e ∣ v := by
    rw [mul_comm,← pow_succ]
    exact dvd_trans (pow_dvd_pow _ bad) d
  have pos : 0 < (2:ℕ)^e := by positivity
  exact (Nat.ne_of_gt pos) (h.symm.trans (Nat.mod_eq_zero_of_dvd eq))

theorem valid_rank {t : ℕ} (hj : j < a.h) (v : a.valid (a.rank j x) t = true) :
    t = j := by
  by_cases hx : x=0
  · simpa [rank,hx,valid,hj] using v
  obtain ⟨lo,eq⟩ := a.rank_hi j hx
  rw [valid,if_neg (not_lt.mpr lo)] at v
  have m := a.multiple j hx
  by_cases ht : t < a.h
  · simp only [eq,if_pos ht,beq_iff_eq] at v
    have k := unique_power m (divides v)
    have k' := unique_power v (divides m)
    omega
  · simp only [eq,if_neg ht,beq_iff_eq] at v
    have k := unique_power m (Nat.dvd_of_mod_eq_zero v)
    omega

theorem rank_inj {y : ℕ} (hj : j < a.h) (e : a.rank j x = a.rank j y) : x = y := by
  by_cases hx : x=0
  · rw [rank,if_pos hx] at e
    by_cases hy : y=0
    · omega
    have := (a.rank_hi j hy).1
    omega
  have ex := a.rank_hi j hx
  by_cases hy : y=0
  · have ey : a.rank j y = j := by simp [rank,hy]
    rw [ey] at e
    omega
  have ey := a.rank_hi j hy
  have eq : a.left j x = a.left j y := by omega
  have := Nat.eq_of_mul_eq_mul_right (a.half_pos j) eq
  omega

theorem right_rank (hj : j < a.h) (x : ℕ) :
    a.right (a.rank j x) j = min a.stop ((2*x+1)*a.half j) := by
  by_cases hx : x=0
  · simp [hx,rank,right,hj]
  obtain ⟨lo,eq⟩ := a.rank_hi j hx
  rw [right,if_neg (not_lt.mpr lo),eq,left,← add_mul,show 2*x-1+2 = 2*x+1 by omega]

#print axioms valid_rank
#print axioms right_rank
end Uniform2754.Packet.Grid
