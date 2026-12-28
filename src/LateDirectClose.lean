import LateDirectUniform

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Finset Ending _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def large (P : Bank.Table) (f n k : ℕ) (i : Bool) (J : TailTable) (V : ℕ → ℕ) (d : ℕ) :=
  if k+d < 9 then pooled P f n k i J d
  else if k+d ≤ n then Ending.Mass.ceiling k d * V (k+d) else 0

def upperBill (F P : Bank.Table) (f b n k c : ℕ) (i : Bool) (L : List Packed.Pair)
    (J : TailTable) (V : ℕ → ℕ) :=
  triangle 16 b n k L c (piece J (readFine F f k i) n k) +
    suffix 16 b n k L c (large P f n k i J V)

variable {n k c f b : ℕ} {i : Bool} {L : List Packed.Pair} {J : TailTable}
    {F P : Bank.Table} {V : ℕ → ℕ}

theorem large_le (hf : f < 4) (hn : n ≤ 28) (d : ℕ)
    (same : k+d ≤ n → ∀ o s, J o (k+d) s = J false (k+d) s)
    (check : k+d ≤ n → k+d < 9 → ∀ s,
      column (sliced f k i) d s ≤ readPool P (6+f) k i d s)
    (peak : k+d ≤ n → 9 ≤ k+d → ∀ s ≤ k+d, J false (k+d) s ≤ V (k+d)) :
    blend (piece J (sliced f k i) n k) d ≤ large P (6+f) n k i J V d := by
  rw [large]
  split
  · next h => exact pooled_le d same (fun p => check p h)
  · next h =>
    split
    · rename_i p
      exact maximum_le (same p) (column_zero hf i)
        (Ending.Mass.upper hf k d i (by omega)) (peak p (by omega))
    · rename_i p
      rw [blend_eq J _ n k d same, if_neg p]

theorem upperBill_le (hf : f < 4) (hn : n ≤ 28) (hl : L.length ≤ n)
    (fine : ∀ e l, e+l < c → k+e+l ≤ n → ∀ o s,
      sliced f k i e l o s ≤ readFine F (6+f) k i e l o s)
    (same : ∀ d, c ≤ d → k+d ≤ n → ∀ o s, J o (k+d) s = J false (k+d) s)
    (check : ∀ d, c ≤ d → k+d ≤ n → k+d < 9 → ∀ s,
      column (sliced f k i) d s ≤ readPool P (6+f) k i d s)
    (peak : ∀ d, c ≤ d → k+d ≤ n → 9 ≤ k+d → ∀ s ≤ k+d, J false (k+d) s ≤ V (k+d)) :
    terminal 16 b n k L J (sliced f k i) ≤ upperBill F P (6+f) b n k c i L J V := by
  refine (cut_le (u:=16) (Or.inl rfl) hl b k c (piece J (sliced f k i) n k)
    (large P (6+f) n k i J V)
    (fun d _ hd => large_le hf hn d (same d hd) (check d hd) (peak d hd))).trans
      (Nat.add_le_add ?_ le_rfl)
  simp only [triangle,total_eq,times_eq]
  refine sum_le_sum fun d hd => Nat.mul_le_mul_left _ (sum_le_sum fun e he => Nat.mul_le_mul_left _ ?_)
  have dc := (lt_min_iff.mp (mem_range.mp hd)).2
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  simp only [Packed.bump, piece]
  apply Nat.mul_le_mul_left
  split
  · next h =>
    rw [terminalDot_eq,terminalDot_eq,contracted,contracted]
    exact sum_le_sum fun o _ => sum_le_sum fun s _ =>
      Nat.mul_le_mul_right _ (fine e (d-e) (by omega) h o s)
  exact le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
