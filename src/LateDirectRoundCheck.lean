import LateDirectRoundRun
import LateDirectSpanBook

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open _root_.Uniform2754.LateProduct.Fast
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows (directPrices)
noncomputable section
set_option maxHeartbeats 1800000

def Scanned (U : Bank.Run.Span.Levels) (n p word m : ℕ) :=
  ∀ j < m, Bank.Run.Span.rowTest U n p word j = true

variable {U : Bank.Run.Span.Levels} {n p word a z b : ℕ}

theorem initial : Scanned U n p word 0 := by
  intro j hj
  omega

theorem grow (h : Scanned U n p word a) (ok : Bank.Run.Span.scan U n p word a z = true) :
    Scanned U n p word z := by
  intro j hj
  by_cases ha : j < a
  · exact h j ha
  have e := Bank.every_ok ok (j-a) (by omega)
  rwa [Nat.add_sub_of_le (by omega : a ≤ j)] at e

theorem rounded_bound (h : LevelsAbove U) (hn : n ≤ 28) (lo : 8 ≤ b) (hi : b ≤ 10)
    (words : ℕ → ℕ)
    (ok : ∀ c : Fin 4, Scanned U n (4*b+c.val) (words c.val) (n+1)) :
    PricesAbove (Bank.Run.Span.rounded U n b words) n b := by
  have previous := price_bound h hn lo hi
  refine ⟨previous.fine,?_⟩
  intro c j s hj hs
  exact (previous.pool c j s hj hs).trans
    (of_decide_eq_true (Bank.every_ok (ok c j (by omega)) s (by omega)))

theorem rounded_book {R : Bank.Run.Prices} {A : Bank.Run.Charges}
    {K : Bank.Run.Directory} {M : Bank.Run.Map} (h : LevelsAbove U)
    (v : TermValid R.fine R.pool) (hn : n ≤ 28) (lo : 8 ≤ b) (hi : b ≤ 10)
    (words : ℕ → ℕ)
    (ok : ∀ c : Fin 4, Scanned U n (4*b+c.val) (words c.val) (n+1))
    (tests : (Bank.Run.Span.rounded U n b words).tests R A K M b n = true) :
    PageBelow n (directPrices.invoices n b) (Lookup.Twin.page (A.book K M b n)) :=
  book_bound (rounded_bound h hn lo hi words ok) v hn lo hi tests

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
