import Alias29ContactsPairTapeCross
namespace Alias29.PairLite.Tape
open Finset Radix
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 11000

abbrev Band (n : ℕ) := Σ d : Fin (n+1), Fin (d.val+1)
def loc (n D : ℕ) (j : Band n) := if j.1.val<D then D*j.1.val+j.2.val else 0
def lower (n D h : ℕ) (L : ℕ → ℕ → ℕ) (j : Band n) :=
  if j.1.val<D then L j.1.val j.2.val * h^(n-j.1.val) else 0
def upper (n D h : ℕ) (U : ℕ → ℕ) (j : Fin (n+1)) :=
  if j.val<D then 0 else U j.val*h^(n-j.val)

theorem locBound (n D : ℕ) (j : Band n) : loc n D j ≤ D*D-1 := by
  rw [loc]
  split
  · rename_i h
    have a := Nat.mul_le_mul_left D h
    rw [Nat.mul_succ] at a
    omega
  exact Nat.zero_le _

theorem mulBand (D d e : ℕ) (hd : d<D) (he : e≤d) :
    D*D-1-(D*d+e) = (D-1-e) + D*(D-1-d) := by
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one]
  have a := Nat.mul_le_mul_left D hd
  rw [Nat.mul_succ] at a
  omega

variable (n D s h : ℕ) (L : ℕ → ℕ → ℕ) (U : ℕ → ℕ)
theorem lowerPack :
    lowCol D s h n L = pack (2^s) (lower n D h L) (fun j => D*D-1-loc n D j) := by
  rw [lowCol,seriesAcc,←Fin.sum_univ_eq_sum_range,pack,Fintype.sum_sigma]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.val<D
  · simp only [lower,loc,if_pos hd,seriesAcc,←Fin.sum_univ_eq_sum_range,Nat.shiftLeft_eq,
      sum_mul,←pow_mul]
    apply sum_congr rfl
    intro e _
    rw [mulBand _ _ _ hd (by omega),Nat.mul_add,pow_add]
    ring
  simp only [lower,if_neg hd,zero_mul,sum_const_zero]

theorem upperPack :
    highCol D s h n U = pack (2^s) (upper n D h U) (fun j => n-j.val) := by
  rw [highCol,seriesAcc,←Fin.sum_univ_eq_sum_range,pack]
  apply sum_congr rfl
  intro d _
  unfold upper
  split <;> simp [Nat.shiftLeft_eq,pow_mul]

theorem lowSum : lowCol D 0 h n L = ∑ j,lower n D h L j := by
  rw [lowerPack]
  simp [pack]
theorem highSum : highCol D 0 h n U = ∑ j,upper n D h U j := by
  rw [upperPack]
  simp [pack]
#print axioms lowSum
#print axioms highSum
end Alias29.PairLite.Tape
