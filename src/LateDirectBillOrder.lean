import LateDirectHeat
import LateDirectHigh
import LateDirectReset
import Uniform2754ChainOrderedProofNativeLibrary

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
open Finset Numeric Ending
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows (directPrices)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {n b a : ℕ} {w v : Window}

theorem sheet_le (B : Fin 11) (A : Library 28) (J : Window → TailTable) (F : ℕ → ℕ → TailTable)
    (r : Raises a w v) (hz : w.z = v.z) (hv : v.k+v.x+v.y+v.z ≤ n)
    (price : ∀ o j s, J w o j s ≤ J v o j s) (i : Bool) :
    (sheet B n A J F).kept i w ≤ (sheet B n A J F).kept i v := by
  have hu : Width 16 := Or.inl rfl
  have t : Raises 3 w v := ⟨r.k,r.x,r.y,Or.inl hz,r.tx,r.ty,r.tz⟩
  have l := length_le 16 B.val 3 (v:=w) (n:=n) (by rw [r.k,r.x,r.y,hz]; exact hv)
  have q := length_le 16 B.val 3 hv
  have h := rates_le hu (show B.val < 11 from B.isLt) t hv
  simp only [rates,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,if_false,r.k] at l q h
  simp only [sheet,r.k]
  rw [terminal_eq hu _ (by omega),terminal_eq hu _ (by omega)]
  refine (branchBelow (b:=B.val) (k:=v.k) (n:=n) hu (by omega) (by omega) h _).trans ?_
  have step (e y : ℕ) (_ : e+y ≤ (Packed.detail 16 B.val n v).length) :
      (∑ _ ∈ ({()} : Finset Unit), contracted (J w) (A v.k i) v.k e y) ≤
        contracted (J v) (A v.k i) v.k e y := by
    rw [sum_singleton]
    unfold contracted
    exact sum_le_sum fun o _ => sum_le_sum fun s _ => Nat.mul_le_mul_left _ (price o _ s.val)
  simpa only [sum_singleton] using
    (sumBranch (b:=B.val) (k:=v.k) (n:=n) (L:=Packed.detail 16 B.val n v) hu (by omega)
      {()} (fun _ => contracted (J w) (A v.k i) v.k) (contracted (J v) (A v.k i) v.k) step)

theorem kept_le (hn : n ≤ 28) (lo : 8 ≤ b) (hi : b ≤ 10)
    (r : Raises a w v) (hz : w.z = v.z) (hv : v.k+v.x+v.y+v.z ≤ n) (i : Bool) (c : Fin 4) :
    (directPrices.make sheet n b c).kept i w ≤ (directPrices.make sheet n b c).kept i v := by
  let p := date b c
  have h : 32 ≤ p.val := by
    simp only [p,date,Nat.mod_eq_of_lt (show 4*b+c.val < 44 by omega)]
    omega
  have eq : 4*(blockOf p).val+p.val%4=p.val := by simp only [blockOf]; omega
  have cert := Invoice.certified h eq (by omega)
  have fine (o : Bool) (j s : ℕ) :
      directPrices.fine n p w o j s ≤ directPrices.fine n p v o j s :=
    Invoice.Heat.ready_le cert hn r hz o j s
  unfold Prices.make
  dsimp only
  split
  · exact sheet_le _ _ _ _ r hz hv fine i
  apply sheet_le _ _ _ _ r hz hv _ i
  intro o j s
  simp only [Prices.choice]
  by_cases front : j < (if n < 20 then 4 else 3)
  · simp only [if_pos front]
    exact fine o j s
  simp only [if_neg front,r.x,r.y,hz,le_refl]

theorem book_ordered (hn : n ≤ 28) (hi : b ≤ 10) :
    Ordered n (directPrices.invoices n b) := by
  intro i a w v r hz hv
  by_cases lo : 8 ≤ b
  · simp only [Prices.invoices,Numeric.book,if_pos lo,r.k,r.x,r.y,hz]
    have same : Numeric.eligible a w = Numeric.eligible a v := by
      simp only [Numeric.eligible,r.k,r.x,r.y,hz]
    by_cases active : Numeric.eligible a v = true
    · simp only [same,if_pos active]
      apply min_le_min le_rfl
      rw [four_eq,four_eq]
      exact sum_le_sum fun c _ => kept_le hn lo hi r hz hv i c
    simp only [same,if_neg active,le_refl]
  simp [Prices.invoices,Numeric.book,if_neg lo,zero]

theorem book_free (n b : ℕ) : Free (directPrices.invoices n b) := by
  intro i j z t _
  by_cases lo : 8 ≤ b <;> simp [Prices.invoices,Numeric.book,lo,Numeric.eligible,zero]

theorem book_zero (n : ℕ) (h : b ≤ 7) (i : Bool) (a : ℕ) (w : Window) :
    (directPrices.invoices n b).fine i a w = 0 := by
  rw [Prices.invoices,Numeric.book,if_neg (by omega)]
  rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Tags
