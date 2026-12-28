import LateDirectDiagonal
import LateDirectBank

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Finset Ending _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def column (A : RateTable 28) (d : ℕ) (s : Fin 29) :=
  ∑ e ∈ range (d+1), d.choose e * ∑ o : Bool, A e (d-e) o s

def readFine (T : Bank.Table) (f k : ℕ) (i : Bool) : RateTable 28 :=
  fun e l o s => Bank.read T (Bank.fine f k e l i o 0) s.val

def charge (T : Bank.Table) (f k : ℕ) (i : Bool) (d s : ℕ) :=
  if f = 9 ∧ 9 ≤ k+d then 2 * Bank.read T (Bank.pool 5 k d i true) s
  else Bank.read T (Bank.pool f k d i false) s

def readPool (T : Bank.Table) (f k : ℕ) (i : Bool) (d : ℕ) (s : Fin 29) :=
  charge T f k i d s.val

def pooled (T : Bank.Table) (f n k : ℕ) (i : Bool) (J : TailTable) (d : ℕ) :=
  if k+d ≤ n then
    total (fun s => times (charge T f k i d s) (J false (k+d) s)) 29
  else 0

def piece (J : TailTable) (A : RateTable 28) (n k e l : ℕ) :=
  if k+e+l ≤ n then terminalDot J A k e l else 0

def invoice (F P : Bank.Table) (f b n k c : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable) :=
  triangle 16 b n k L c (piece J (readFine F f k i) n k) + suffix 16 b n k L c (pooled P f n k i J)

theorem blend_eq (J : TailTable) (A : RateTable 28) (n k d : ℕ)
    (same : k+d ≤ n → ∀ o s, J o (k+d) s = J false (k+d) s) :
    blend (piece J A n k) d =
      if k+d ≤ n then ∑ s : Fin 29, column A d s * J false (k+d) s.val else 0 := by
  rw [blend, total_eq]
  split
  · next h =>
    simp only [column, sum_mul]
    rw [sum_comm (s := (univ : Finset (Fin 29)))]
    refine sum_congr rfl fun e he => ?_
    have ed := Nat.le_of_lt_succ (mem_range.mp he)
    rw [piece, if_pos (by omega : k+e+(d-e) ≤ n), terminalDot_eq, contracted,
      Nat.add_assoc k e, Nat.add_sub_of_le ed, sum_comm, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [same h, sum_mul, mul_sum, mul_assoc]
  · next h =>
    apply sum_eq_zero
    intro e he
    have ed := Nat.le_of_lt_succ (mem_range.mp he)
    rw [piece, if_neg (by omega : ¬ k+e+(d-e) ≤ n), mul_zero]

variable {n k c f b : ℕ} {i : Bool} {L : List Packed.Pair} {J : TailTable}
    {A : RateTable 28} {F P : Bank.Table}

theorem fourth_le (d : ℕ) (s : Fin 29) (hd : 9 ≤ k+d) (R : ℕ → Fin 3 → ℕ)
    (row : ∀ e ≤ d, A e (d-e) true s + A e (d-e) false s ≤ R e 0 + 2 * R e 1 + R e 2)
    (prebound : (∑ e ∈ range (d+1), d.choose e * (R e 0 + R e 1 + R e 2)) ≤
      Bank.read P (Bank.pool 5 k d i true) s.val) :
    column A d s ≤ readPool P 9 k i d s := by
  rw [readPool, charge, if_pos ⟨rfl,hd⟩]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 prebound)
  rw [column, mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [Fintype.sum_bool, mul_left_comm 2]
  apply Nat.mul_le_mul_left
  exact (row e (Nat.le_of_lt_succ (mem_range.mp he))).trans (by omega)

theorem pooled_le (d : ℕ)
    (same : k+d ≤ n → ∀ o s, J o (k+d) s = J false (k+d) s)
    (ok : k+d ≤ n → ∀ s, column A d s ≤ readPool P f k i d s) :
    blend (piece J A n k) d ≤ pooled P f n k i J d := by
  rw [blend_eq J A _ _ _ same, pooled]
  split
  · next h =>
    rw [total_eq, ← Fin.sum_univ_eq_sum_range]
    exact sum_le_sum fun s _ => by rw [times_eq]; exact Nat.mul_le_mul_right _ (ok h s)
  exact le_rfl

theorem invoice_le (hl : L.length ≤ n)
    (fine : ∀ e l, e+l < c → k+e+l ≤ n → ∀ o s, A e l o s ≤ readFine F f k i e l o s)
    (same : ∀ d, c ≤ d → k+d ≤ n → ∀ o s, J o (k+d) s = J false (k+d) s)
    (pool : ∀ d, c ≤ d → k+d ≤ n → ∀ s, column A d s ≤ readPool P f k i d s) :
    terminal 16 b n k L J A ≤ invoice F P f b n k c i L J := by
  refine (cut_le (u:=16) (Or.inl rfl) hl b k c (piece J A n k) (pooled P f n k i J)
    (fun d _ hd => pooled_le d (same d hd) (pool d hd))).trans (Nat.add_le_add ?_ le_rfl)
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
