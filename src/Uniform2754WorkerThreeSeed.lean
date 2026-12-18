import Uniform2754WorkerThreeFold

namespace Uniform2754.ThreeFold
open Finset

/-- At the last block the terminal vector is supported only at A=C=D=0.
Thus every contracted label comes from B, with no fourth-window discount. -/
theorem contract_seed (H : ℕ) (terminal : ℕ → ℕ → ℚ) (i L y : ℕ) :
    contract (seed H terminal) i L 0 y 0 =
      (L.factorial : ℚ) * (y+L).choose L *
        (if i+(y+L) ≤ H then terminal i (y+L) else 0) := by
  unfold contract
  rw [sum_eq_single_of_mem L (mem_range.mpr (by omega))]
  · rw [Nat.sub_self, Nat.zero_add, sum_range_succ, sum_range_zero, zero_add]
    simp [phi, seed, row]
  · intro j hj hjL
    have h := mem_range.mp hj
    refine sum_eq_zero fun c hc => ?_
    simp [seed, row]
    intro hc0 hc1
    omega

/-- Exact last-block coefficient without calling the general contraction. -/
def last (H : ℕ) (R : Rates) (terminal : ℕ → ℕ → ℚ) (k A B : ℕ) : ℚ :=
  ∑ e ∈ range (A+1), ∑ p ∈ range (B+1), ∑ l ∈ range (e+p+1),
    ∑ m ∈ range 16, ∑ i ∈ range (k+(A-e)+1), ∑ r ∈ range (k+(A-e)-i+1),
      let a := k+(A-e)
      let L := l+r
      let u := B-p+L
      R.rank 32 m k (A-e) i * R.slot 32 (band (L+(B-p))) m a (e+p) l e *
        (a-i).choose r / (2:ℚ)^(8*r) *
        ((L.factorial : ℚ) * u.choose L * (if i+u ≤ H then terminal i u else 0))

theorem last_eq (H : ℕ) (R : Rates) (terminal : ℕ → ℕ → ℚ) (k A B : ℕ)
    (h : k+A+B ≤ H) :
    kernel H R 32 (seed H terminal) (row k A B 0 0) = last H R terminal k A B := by
  simp only [kernel, row, Nat.add_zero, h, implies_true, and_self, if_true]
  unfold last
  iterate 6 refine sum_congr rfl fun _ _ => ?_
  simp only [piece, if_true, Nat.add_zero, contract_seed]

#print axioms contract_seed
#print axioms last_eq
end Uniform2754.ThreeFold
