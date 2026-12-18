import Uniform2754ChainCompactFullBatch
import Uniform2754ChainDetailedCap
namespace Uniform2754.ChainCompact.Full.Vector
open Finset Uniform2754.Small
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 200000

theorem dest_lt (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) (i : ℕ) :
    destination p q b s high i < 2^293 := by
  unfold destination
  split
  · exact (ChainDetailed.dyadicCap _ _ _ _ _ _).trans_lt (by decide)
  exact value_lt _ _ _ _ (by decide)

theorem role_lt (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) (hk : s.k+t+l ≤ 8) (i : ℕ) :
    role blob p q u b s i t l r high < 2^464 := by
  simp only [role,pay_eq]
  rw [End.enumerate _ _ _ (by intros; simp [fieldAt])]
  have bound (n : ℕ) (f : ℕ → ℕ) (M : ℕ) (h : ∀ j, f j ≤ M) :
      ∑ j ∈ range n, f j ≤ n*M := by
    simpa using (sum_le_sum (s:=range n) (f:=f) (g:=fun _=>M) (fun j _ => h j))
  refine lt_of_le_of_lt (bound _ _ (9*(13*(2^160*2^293))) ?_) ?_
  · intro a
    refine le_trans (bound _ _ (13*(2^160*2^293)) ?_) (Nat.mul_le_mul_right _ (by omega))
    intro c
    apply bound
    intro j
    exact Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^160)).le
      (dest_lt p q b _ high _).le
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show s.k+(t+l)+1 ≤ 9 by omega)) (by decide)

theorem fast_lt (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) (hk : s.k+t+l ≤ 8) (i : ℕ) (hi : i<66) :
    Batch.fastRole blob p q u b s i t l r high < 2^464 := by
  rw [Batch.role_eq _ _ _ _ _ _ _ _ _ _ _ hi]
  exact role_lt blob p q u b s t l r high hk i

theorem amount_lt (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l : ℕ) (boost high : Bool) (hk : s.k+t+l ≤ 8) (hm : t+l ≤ 4) (i : ℕ) (hi : i<66) :
    Batch.amount blob p q u b s i t l boost high < 2^488 := by
  have h (r : ℕ) := fast_lt blob p q u b s t l r high hk i hi
  have h1 := h 1
  have h2 := h 2
  have h5 := h 5
  have h6 := h 6
  simp only [Batch.amount,Mix.spike]
  split
  · omega
  split
  · omega
  have hr : 4^l ≤ (4:ℕ)^4 := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hr) (h 0).le) (by decide)

#print axioms amount_lt
end Uniform2754.ChainCompact.Full.Vector
