import LateDirectSpanBound
import LateDirectSumCheck
import Uniform2754ChainOrderedProofNativeLibrary

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Ending _root_.Uniform2754.LateProduct.Fast
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows (directPrices)
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

def LevelsAbove (U : Bank.Run.Span.Levels) :=
  ∀ p : Fin 44, 32 ≤ p.val → Invoice.Rows.Bound p (U.read p.val)

theorem price_bound {U : Bank.Run.Span.Levels} {n b : ℕ}
    (h : LevelsAbove U) (hn : n ≤ 28) (lo : 8 ≤ b) (hi : b ≤ 10) :
    PricesAbove (Bank.Run.Span.prices U.read n b) n b := by
  have loc (c : Fin 4) : (date b c).val = 4*b+c.val :=
    Nat.mod_eq_of_lt (by omega)
  have low (c : Fin 4) : 32 ≤ (date b c).val := by rw [loc]; omega
  have hm (c : Fin 4) : ∀ d ∈ Invoice.degrees (date b c), d ≤ 28 := by
    let p := date b c
    have eq : 4*(blockOf p).val+p.val%4=p.val := by simp only [blockOf]; omega
    have cert := Invoice.certified (low c) eq (by omega)
    intro d hd
    apply cert.degree
    rw [Invoice.degreeEq]
    exact hd
  have small (c : Fin 4) (d a r : ℕ) : U.read (date b c).val d a r ≤ 2^224-1 :=
    min_le_left _ _
  constructor
  · intro c w _ _ o j s _ _
    have v := Invoice.Rows.fine_bound (h _ (low c)) (small c) hn (hm c) w o j s
    rw [loc] at v
    exact v
  intro c j s hj hs
  have v := Invoice.Rows.pool_bound (h _ (low c)) (small c) hn (hm c) j s hj hs
  rw [loc] at v
  exact v

theorem calculated {U : Bank.Run.Span.Levels} {R : Bank.Run.Prices} {n b : ℕ}
    {A : Bank.Run.Charges} {K : Bank.Run.Directory} {M : Bank.Run.Map}
    (h : LevelsAbove U) (v : TermValid R.fine R.pool) (hn : n ≤ 28)
    (lo : 8 ≤ b) (hi : b ≤ 10)
    (ok : (Bank.Run.Span.prices U.read n b).tests R A K M b n = true) :
    PageBelow n (directPrices.invoices n b) (Lookup.Twin.page (A.book K M b n)) :=
  book_bound (price_bound h hn lo hi) v hn lo hi ok

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
