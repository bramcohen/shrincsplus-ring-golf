import LateDirectBankFine
import LateDirectBankRows
import LateDirectTenRead

namespace Uniform2754.LateProduct.Fast.Bank
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option exponentiation.threshold 16000

theorem check_congr {T : Table} {pos n : ℕ} {r q : ℕ → ℕ}
    (same : ∀ s < n, r s = q s) :
    check T pos r n = check T pos q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [check, check, ih (fun s hs => same s (by omega)), same n (by omega)]

def index (u b : ℕ) := if b = 0 then 0 else if b = 1 then
  (if u = 16 then 1 else if u = 32 then 2 else 3) else if b < 8 then 4 else 5

theorem representative {u : ℕ} (hu : u = 16 ∨ u = 32 ∨ u = 64) (b : ℕ) :
    Box.eval (width (index u b)) (block (index u b)) = Box.eval u b := by
  rw [← Box.family_eq u b]
  by_cases h0 : b = 0
  · simp only [Box.family, index, if_pos h0]; rfl
  by_cases h1 : b = 1
  · rcases hu with rfl | rfl | rfl <;> simp [Box.family, index, width, block, h1]
  by_cases h8 : b < 8 <;> simp [Box.family, index, width, block, h0, h1, h8]

theorem digit_eq {u b k e l s : ℕ} {i o : Bool} (t : Fin 3)
    (hu : u = 16 ∨ u = 32 ∨ u = 64)
    (h : (b = 0 ∧ e+l = 0 ∧ k ≤ 28) ∨ (b ≠ 0 ∧ k+e+l ≤ 10)) (hs : s ≤ k+e+l) :
    digit (index u b) k e l i o t.val s = Direct.rate u b k e l i o t.val s := by
  rcases h with ⟨rfl,_,_⟩ | ⟨hb,h⟩
  · simp only [digit, index, if_true, Direct.rate, Fold.R, Raw.readRate,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, ← Nat.pow_mul,
      show 544*29=15776 by decide]
    rw [← Box.family_eq u 0]
    rfl
  have ne : index u b ≠ 0 := by unfold index; split_ifs <;> omega
  rw [digit, if_neg ne]
  change Ten.read (width (index u b)) (block (index u b)) k e l i o t.val s = _
  rw [Ten.read_eq t h hs]
  simp only [Direct.rate, representative hu b]

end Uniform2754.LateProduct.Fast.Bank

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem column_ok {T : Bank.Table} {u b k e l : ℕ} {i : Bool} (hu : Width u)
    (h : (b = 0 ∧ e+l = 0 ∧ k ≤ 28) ∨ (b ≠ 0 ∧ k+e+l ≤ 10))
    (ok : Bank.column T (Bank.index u b) e l i = true) (o : Bool) :
    check T (Bank.index u b) k e l i o (Direct.rate u b k e l i o) = true := by
  unfold Bank.column at ok
  have len : k < (if Bank.index u b = 0 then 29 else 11-(e+l)) := by
    unfold Bank.index
    split_ifs <;> omega
  have both := Bank.every_ok ok k len
  rw [Bool.and_eq_true] at both
  have test : Bank.compareRow T (Bank.index u b) k e l i o = true := by
    cases o
    · exact both.1
    exact both.2
  have eq (t : Fin 3) (s : ℕ) (hs : s < k+e+l+1) :=
    Bank.digit_eq (i:=i) (o:=o) (s:=s) t hu h (by omega)
  unfold Bank.compareRow at test
  simp only [check, Bool.and_eq_true] at test ⊢
  constructor
  · exact (Bank.check_congr (eq 0)).symm.trans test.1
  · exact (Bank.check_congr (n:=k+e+l+1) (fun s hs => congrArg₂ Nat.add (eq 1 s hs) (eq 2 s hs))).symm.trans test.2

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
