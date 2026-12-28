import LateDirectTwinLow
import LateDirectMidRun
import LateDirectDiagonal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
open Finset Sparse Numeric.Diagonal _root_.Uniform2754.LateProduct.Fast _root_.Alias29.Radix
noncomputable section
set_option maxHeartbeats 2400000

variable {L : List Packed.Pair} {n k d Z bits C R B u b : ℕ}

theorem univariate (len : L.length ≤ n) (dn : d ≤ n)
    (cap : Packed.value (Diagonal.lift L) 1 0 < 2^bits)
    (value : Z = Packed.value (Diagonal.lift L) (2^bits) 0) :
    Bank.Run.digit Z bits d = Blend.coeff (Diagonal.lift L) d := by
  obtain ⟨c,_,expansion⟩ := Blend.expansion n (Diagonal.lift L) (by simpa [Diagonal.lift] using len)
  have symm : ∀ p ∈ Diagonal.lift L, p true = p false := by
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    rfl
  have old : (∑ j ∈ range (n+1), c j * 2^j) < Packed.base (Diagonal.lift L) := by
    change _ < Packed.value (Diagonal.lift L) 1 1 + 1
    rw [Blend.join_vars _ symm,expansion]
    exact Nat.lt_succ_self _
  have oldBound (j : ℕ) (hj : j < n+1) : c j < Packed.base (Diagonal.lift L) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ 2 (by decide)))
      (Blend.digit_bound old j (by omega))
  have newBound (j : ℕ) (hj : j < n+1) : c j < 2^bits := by
    rw [expansion] at cap
    simp only [one_pow,mul_one] at cap
    exact lt_of_le_of_lt (single_le_sum (f:=c) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) cap
  have read (S : ℕ) (hs : 0 < S) (h : ∀ j < n+1, c j < S) :
      Packed.value (Diagonal.lift L) S 0 / S^d % S = c d := by
    rw [← atPower,expansion]
    exact extract S hs _ _ h _ (by omega)
  rw [Bank.Run.digit,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,value,
    read _ (by positivity) newBound,Blend.coeff]
  exact (read _ (Nat.succ_pos _) oldBound).symm

theorem middle (L : List Packed.Pair) (len : L.length ≤ n)
    (cap : Packed.value (Diagonal.lift L) 1 0 < 2^bits)
    (value : Z = Packed.value (Diagonal.lift L) (2^bits) 0)
    (hd : 0 < den u b) (ha : 0 < 16*Paths.radix b)
    (P H G : ℕ → ℕ)
    (h : ∀ d ≤ n, 6-k ≤ d → d < 11-k → Twin C R B (P d) (H d) (G d)) :
    Twin C R (Bank.Run.midBudget (den u b) (16*Paths.radix b) n bits B)
      (Bank.Run.middle (den u b) (16*Paths.radix b) n k bits Z P)
      (suffix u b n k L (6-k) (fun d => if d < 11-k then H d else 0))
      (suffix u b n k L (6-k) (fun d => if d < 11-k then G d else 0)) := by
  simp only [Bank.Run.middle,total_eq_run,times,suffix,Bank.Run.midBudget,Blend.weight]
  apply sum
  intro d lt
  have dn := Nat.le_of_lt_succ lt
  by_cases lo : 6-k ≤ d
  · simp only [if_pos lo]
    by_cases hi : d < 11-k
    · simp only [if_pos hi,← univariate len dn cap value]
      exact ((h d dn lo hi).mul _).widen
        (Nat.mul_le_mul_right B (Nat.mul_le_mul (digit_bound Z bits d)
          (Nat.mul_le_mul (Nat.pow_le_pow_right hd (Nat.sub_le n d))
            (Nat.pow_le_pow_right ha (Nat.sub_le n (k+d))))))
    simp only [if_neg hi,mul_zero]
    exact zero _ _ _
  simp only [if_neg lo]
  exact zero _ _ _

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup.Twin
