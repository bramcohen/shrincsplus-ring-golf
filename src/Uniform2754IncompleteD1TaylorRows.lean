import Uniform2754IncompleteD1TaylorStrict
namespace Uniform2754.SideEval.Wide.Thinning
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

def rows (w q n : ℕ) (m : ℕ → ℕ → ℕ) :=
  vec ((2*q+1)*w) n (fun i => source w q (m i))

def fits (w q : ℕ) (m : ℕ → ℕ) :=
  (∑ k ∈ range (q+1), k.factorial * m k) * ((q+1)*q.factorial) < 2^w

theorem vecCeiling (w q : ℕ) (f : ℕ → ℕ) :
    vec w (q+1) f ≤ (∑ k ∈ range (q+1), f k) * (2^w)^q := by
  rw [vec,_root_.Alias29.Radix.encode,sum_mul]
  apply sum_le_sum
  intro k hk
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp hk)))

theorem productSize {w q : ℕ} {m : ℕ → ℕ} (h : fits w q m) :
    source w q m * kernel w q < 2^((2*q+1)*w) := by
  have b : kernel w q ≤ ((q+1)*q.factorial) * (2^w)^q := by
    refine (vecCeiling w q _).trans (Nat.mul_le_mul_right _ ?_)
    refine (sum_le_sum (fun k _ => Nat.div_le_self q.factorial (q-k).factorial)).trans ?_
    simp
  refine lt_of_le_of_lt (Nat.mul_le_mul (vecCeiling w q _) b) ?_
  rw [mul_mul_mul_comm,←pow_add,show q+q = 2*q by omega,
    Nat.mul_comm (2*q+1) w,pow_mul (2:ℕ) w (2*q+1),pow_succ' (2^w : ℕ) (2*q)]
  exact Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < ((2:ℕ)^w)^(2*q))

theorem fits.room {w q : ℕ} {m : ℕ → ℕ} (h : fits w q m) :
    ∑ k ∈ range (q+1), k.factorial * m k * q.factorial < 2^w := by
  rw [←sum_mul]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos q))) h

theorem rowAt {w q n i : ℕ} (m : ℕ → ℕ → ℕ) (hi : i < n)
    (h : ∀ i < n, fits w q (m i)) (K : ℕ) (le : K ≤ kernel w q) :
    digit ((2*q+1)*w) i (rows w q n m * K) = source w q (m i) * K := by
  rw [rows,mul_comm _ K,times,digitVec _ hi,mul_comm]
  intro j hj
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ le).trans_lt (productSize (h j hj))

theorem readRows {w q n i : ℕ} (m : ℕ → ℕ → ℕ) (hi : i < n)
    (h : ∀ i < n, fits w q (m i)) (cap : q.factorial < 2^w) (j : ℕ) :
    digit w (q+j) (digit ((2*q+1)*w) i (rows w q n m * kernel w q)) =
      q.factorial * j.factorial * thin q (m i) j := by
  rw [rowAt m hi h _ le_rfl]
  exact product _ cap (h i hi).room j

theorem readStrict {w q n i : ℕ} (m : ℕ → ℕ → ℕ) (hi : i < n)
    (h : ∀ i < n, fits w q (m i)) (cap : q.factorial < 2^w) (j : ℕ) :
    digit w (q+j) (digit ((2*q+1)*w) i (rows w q n m * strictKernel w q)) =
      q.factorial * j.factorial * strictThin q (m i) j := by
  rw [rowAt m hi h _ (show strictKernel w q ≤ kernel w q by
    rw [kernelSplit]; exact Nat.le_add_right _ _)]
  exact strictProduct _ cap (h i hi).room j

#print axioms readRows
#print axioms readStrict
#print axioms rowAt
end Uniform2754.SideEval.Wide.Thinning
