import LateDirectEndRun
import LateDirectTermValid
import LateDirectHigh
import LateDirectGridRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Finset Ending Lookup.Twin _root_.Uniform2754.LateProduct.Fast
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows (directPrices)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

structure PricesAbove (T : Bank.Run.Ends) (n b : ℕ) : Prop where
  fine : ∀ (c : Fin 4) (w : Window), w.k+w.x+w.y+w.z ≤ n → eligible 3 w = true →
    ∀ o j s, j < Bank.Run.Ends.cut n → s ≤ j →
    directPrices.fine n (date b c) w o j s ≤ T.fine c.val (pack w) o j s
  pool : ∀ (c : Fin 4) p s, p ≤ n → s ≤ p →
    directPrices.pool n (date b c) 0 false p s ≤ T.pool c.val p s

theorem maximum_le_peak (F : ℕ → ℕ) {s t : ℕ} (h : s < t) :
    F s ≤ Bank.Run.Ends.maximum F t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Bank.Run.Ends.maximum]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|rfl
    · exact le_max_of_le_left (ih lt)
    exact le_max_right _ _

theorem terminal_mono {J K : TailTable} {f b n k : ℕ} (hf : f < 4)
    (L : List Packed.Pair) (i : Bool)
    (h : ∀ o j s, j ≤ n → s ≤ j → J o j s ≤ K o j s) :
    terminal 16 b n k L J (sliced f k i) ≤ terminal 16 b n k L K (sliced f k i) := by
  simp only [terminal,triangle,total_eq,times_eq,Packed.bump]
  refine sum_le_sum fun d _ => Nat.mul_le_mul_left _ (sum_le_sum fun e _ =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
  split
  · rename_i hj
    rw [terminalDot_eq,terminalDot_eq]
    unfold contracted
    refine sum_le_sum fun o _ => sum_le_sum fun s _ => ?_
    by_cases hs : s.val ≤ k+e+(d-e)
    · exact Nat.mul_le_mul_left _ (h _ _ _ hj hs)
    rw [sliced_zero hf i o s (lt_of_not_ge hs),zero_mul,zero_mul]
  exact le_rfl

variable {T : Bank.Run.Ends} {n b : ℕ}

theorem pool_price (h : PricesAbove T n b) (c : Fin 4) (r : ℕ) (o : Bool)
    (j s : ℕ) (hj : j ≤ n) (hs : s ≤ j) :
    directPrices.pool n (date b c) r o j s ≤ T.base n c.val r j s := by
  have eq : coarseCount n r j s = coarseCount n 0 (min n (j+r)) s := by
    unfold coarseCount
    omega
  have z := h.pool c (min n (j+r)) s (by omega) (by omega)
  simpa only [directPrices,Invoice.readyPool,eq,Bank.Run.Ends.base] using z

theorem location (lo : 8 ≤ b) (hi : b ≤ 10) (c : Fin 4) :
    (blockOf (date b c)).val = b ∧ (date b c).val%4 = c.val := by
  simp only [blockOf,date,Nat.mod_eq_of_lt (show 4*b+c.val < 44 by omega)]
  omega

def choice (n : ℕ) (p : Fin 44) (w : Window) : TailTable :=
  if n ≤ 8 then directPrices.fine n p w else directPrices.choice n p w

theorem choice_le (h : PricesAbove T n b) (c : Fin 4) (w : Window)
    (hw : w.k+w.x+w.y+w.z ≤ n) (ha : eligible 3 w = true) (o : Bool)
    (j s : ℕ) (hj : j ≤ n) (hs : s ≤ j) :
    choice n (date b c) w o j s ≤ T.price n c.val (pack w) o j s := by
  by_cases small : n ≤ 8
  · have lt : j < Bank.Run.Ends.cut n := by rw [Bank.Run.Ends.cut,if_pos small]; omega
    rw [choice,if_pos small,Bank.Run.Ends.price,if_pos lt]
    exact h.fine c w hw ha o j s lt hs
  rw [choice,if_neg small,Prices.choice,Bank.Run.Ends.price,Bank.Run.Ends.cut,if_neg small]
  by_cases front : j < (if n < 20 then 4 else 3)
  · rw [if_pos front,if_pos front]
    exact h.fine c w hw ha o j s (by rwa [Bank.Run.Ends.cut,if_neg small]) hs
  rw [if_neg front,if_neg front]
  exact pool_price h c (w.x+w.y+w.z) o j s hj hs

variable {F P : Bank.Table}

theorem other_le (h : PricesAbove T n b) (v : TermValid F P) (hn : n ≤ 28)
    (lo : 8 ≤ b) (hi : b ≤ 10) (c : Fin 4) (i : Bool) (k r : ℕ) (hk : k+r ≤ n) :
    (directPrices.make sheet n b c).other i k r ≤
      upperBill F P (6+c.val) b n k 0 i (Packed.pool 16 b n k r)
        (fun _ => T.base n c.val r) (T.peak n c.val r) := by
  obtain ⟨bb,ff⟩ := location lo hi c
  have hl : (Packed.pool 16 b n k r).length ≤ n := by
    simp only [Packed.pool,List.length_append,List.length_replicate]
    omega
  have eq : (directPrices.make sheet n b c).other i k r =
      terminal 16 b n k (Packed.pool 16 b n k r)
        (directPrices.pool n (date b c) r) (sliced c.val k i) := by
    unfold Prices.make
    split <;> simp only [sheet,bb,ff,directPrices]
  rw [eq]
  refine (terminal_mono (K:=fun _ => T.base n c.val r) c.isLt _ i (pool_price h c r)).trans
    (from_tables v c.isLt hn hl ?_ ?_ ?_)
  · intro d hd; omega
  · intros; rfl
  intro d _ _ _ s hs
  exact maximum_le_peak _ (Nat.lt_succ_of_le hs)

theorem kept_le (h : PricesAbove T n b) (v : TermValid F P) (hn : n ≤ 28)
    (lo : 8 ≤ b) (hi : b ≤ 10) (c : Fin 4) (i : Bool) (w : Window)
    (hw : w.k+w.x+w.y+w.z ≤ n) (ha : eligible 3 w = true) :
    (directPrices.make sheet n b c).kept i w ≤
      upperBill F P (6+c.val) b n w.k (Bank.Run.Ends.limit n-w.k) i
        (Packed.detail 16 b n w) (T.price n c.val (pack w))
        (T.peak n c.val (w.x+w.y+w.z)) := by
  obtain ⟨bb,ff⟩ := location lo hi c
  have size (a t m : ℕ) : (Packed.cohort (den 16 b) a t m).length = m := by
    cases m <;> simp [Packed.cohort]
  have hl : (Packed.detail 16 b n w).length ≤ n := by
    simp only [Packed.detail,List.length_append,List.length_replicate,size]
    omega
  have eq : (directPrices.make sheet n b c).kept i w =
      terminal 16 b n w.k (Packed.detail 16 b n w)
        (choice n (date b c) w) (sliced c.val w.k i) := by
    unfold Prices.make choice
    split <;> simp only [sheet,bb,ff,directPrices]
  rw [eq]
  have cap : Bank.Run.Ends.limit n ≤ 9 := by
    unfold Bank.Run.Ends.limit Bank.Run.Ends.cut
    split_ifs <;> omega
  have cut : Bank.Run.Ends.cut n ≤ Bank.Run.Ends.limit n := le_max_left _ _
  have small : w.k ≤ 3 := (of_decide_eq_true ha).2.1
  refine (terminal_mono (K:=T.price n c.val (pack w)) c.isLt _ i (choice_le h c w hw ha)).trans
    (from_tables v c.isLt hn hl ?_ ?_ ?_)
  · intro d hd _; omega
  · intro d hd _ o s
    simp only [Bank.Run.Ends.price,if_neg (show ¬w.k+d < Bank.Run.Ends.cut n by omega)]
  intro d hd _ _ s hs
  rw [Bank.Run.Ends.price,if_neg (show ¬w.k+d < Bank.Run.Ends.cut n by omega)]
  exact maximum_le_peak _ (Nat.lt_succ_of_le hs)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
