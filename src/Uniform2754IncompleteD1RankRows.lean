import Uniform2754IncompleteD1RankTree
namespace Uniform2754.SideEval.Wide.RankColumn
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

/-- Reduce over a packed array by splitting both the length and the literal. -/
def rowSum (f : ℕ → ℕ) (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => f (x%2^w)
  | d+1, n, x =>
    let k := n/2
    if n ≤ 1 then f (x%2^w) else
      rowSum f w d k (x%2^(k*w)) + rowSum f w d (n-k) (x/2^(k*w))

theorem rowSumEq (f : ℕ → ℕ) (w d n x : ℕ) (lo : 0 < n) (hi : n ≤ 2^d) :
    rowSum f w d n x = ∑ i ∈ range n, f (digit w i x) := by
  induction d generalizing n x with
  | zero =>
    rw [pow_zero] at hi
    simp [show n = 1 by omega,rowSum,digit]
  | succ d ih =>
    rw [pow_succ] at hi
    rw [rowSum]
    split
    · simp [show n = 1 by omega,digit]
    rw [ih _ _ (by omega) (by omega),ih _ _ (by omega) (by omega)]
    conv => rhs; arg 1; arg 1; rw [show n = n/2+(n-n/2) by omega]
    rw [sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i h
      rw [mem_range] at h
      have e : n/2*w = i*w + (n/2-i)*w := by rw [←Nat.add_mul,Nat.add_sub_of_le h.le]
      have dvd : 2^w ∣ (2:ℕ)^((n/2-i)*w) :=
        Nat.pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
      rw [digit,e,pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dvd]
      rfl
    · apply sum_congr rfl
      intro i _
      rw [digit,digit,Nat.div_div_eq_div_mul,←pow_add,←Nat.add_mul]

#print axioms rowSumEq
end Uniform2754.SideEval.Wide.RankColumn
