import LateDirectSumRead
import LateDirectEndRead
import LateDirectBillRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Ending Lookup Lookup.Twin _root_.Uniform2754.LateProduct.Fast
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows (directPrices)
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

variable {T : Bank.Run.Ends} {R : Bank.Run.Prices} {n b : ℕ}

theorem pooled_bound (h : PricesAbove T n b) (v : TermValid R.fine R.pool) (hn : n ≤ 28)
    (lo : 8 ≤ b) (hi : b ≤ 10) (c : Fin 4) (i : Bool) (k r : ℕ) (hk : k+r ≤ n) :
    (directPrices.make sheet n b c).other i k r ≤ T.other R.pool b n i k r c.val := by
  have len : (Packed.pool 16 b n k r).length ≤ n := by
    simp only [Packed.pool,List.length_append,List.length_replicate]
    omega
  refine (other_le h v hn lo hi c i k r hk).trans (le_of_eq ?_)
  rw [Bank.Run.Ends.other,upper_read _ _ _ _ _ _ _ _ _ len (wide_read b n k r)]
  simp [upperBill,triangle,total]

theorem kept_bound (h : PricesAbove T n b) (v : TermValid R.fine R.pool) (hn : n ≤ 28)
    (lo : 8 ≤ b) (hi : b ≤ 10) (c : Fin 4) (i : Bool) (w : Window)
    (hw : w.k+w.x+w.y+w.z ≤ n) (ha : Numeric.eligible 3 w = true) :
    (directPrices.make sheet n b c).kept i w ≤ T.kept R b n i (pack w) c.val := by
  have size (a t m : ℕ) : (Packed.cohort (den 16 b) a t m).length = m := by
    cases m <;> simp [Packed.cohort]
  have len : (Packed.detail 16 b n w).length ≤ n := by
    simp only [Packed.detail,List.length_append,List.length_replicate,size]
    omega
  refine (kept_le h v hn lo hi c i w hw ha).trans (le_of_eq ?_)
  simp only [Bank.Run.Ends.kept,upperBill]
  refine congrArg₂ (· + ·) (lower_read _ _ _ _ _ _ _ _ len ?_).symm
    (upper_read _ _ _ _ _ _ _ _ _ len ?_).symm
  · exact fun x y => Twin.direct x y 16 b n 3 (pack w)
  exact fun x => Twin.symmetric x 0 16 b n 3 (pack w)

theorem four_le {f : Fin 4 → ℕ} {g : ℕ → ℕ} (h : ∀ c, f c ≤ g c.val) :
    four f ≤ Bank.Run.Ends.sum4 g :=
  Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (Nat.add_le_add (h 2) (h 3))

theorem book_bound {A : Bank.Run.Charges} {K : Bank.Run.Directory} {M : Bank.Run.Map}
    (h : PricesAbove T n b) (v : TermValid R.fine R.pool) (hn : n ≤ 28)
    (lo : 8 ≤ b) (hi : b ≤ 10) (ok : T.tests R A K M b n = true) :
    PageBelow n (directPrices.invoices n b) (page (A.book K M b n)) := by
  rw [Bank.Run.Ends.tests,Bool.and_eq_true] at ok
  exact Twin.charges (A:=A) (K:=K) (M:=M) (b:=b) (n:=n) (directPrices.make sheet n)
    (fun i k r hk => four_le (fun c => pooled_bound h v hn lo hi c i k r hk))
    (fun i w hw ha => four_le (fun c => kept_bound h v hn lo hi c i w hw ha))
    ok.1 ok.2

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
