import LateDirectLoad
import LateDirectSixHigh
import LateDirectLevelProof
import LateDirectPartitionRead
import LateDirectRootRead
import LateDirectTermTables

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
open Reentry.Paired.Forest.Single.Prefix.Mixed
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Numeric Numeric.Lookup Tags
open _root_.Uniform2754.LateProduct.Fast.Bank.Run.Shared
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {n b u N : ℕ} {A : Bank.Run.Charges} {words : ℕ → ℕ}

theorem paid (hn : n ≤ 28) (lo : 8 ≤ b) (hi : b ≤ 10) (p : Paid n b A words) :
    PageBelow n (directPrices.invoices n b) (Twin.page (A.book Bank.Run.Shared.key Bank.Run.Shared.indexMap b n)) := by
  refine Numeric.Diagonal.rounded_book (R:=Bank.Run.Shared.rates) (A:=A)
    (K:=Bank.Run.Shared.key) (M:=Bank.Run.Shared.indexMap) (U:=Bank.Run.Span.terminalLevels)
    Ending.Invoice.Scale.checked
    Numeric.Diagonal.terminal_valid hn lo hi words ?_ (Wire.invoice p.other p.kept)
  intro c
  fin_cases c
  · exact Wire.scanned p.first
  · exact Wire.scanned p.second
  · exact Wire.scanned p.third
  · exact Wire.scanned p.fourth

theorem cell (hn : n ≤ 28) (hu : Width u) (h : Load n u N) :
    ∃ T, Cell (Twin.prices Bank.Run.Shared.rates) u n N T := by
  obtain ⟨slots,D,f,g,l,invoices,tests⟩ := h
  let X := Bank.Run.Shared.assemble n slots D
  refine ⟨Wire.tape X n,?_,?_,Wire.start_read X _ u n N hn tests.root⟩
  · intro b top
    by_cases hb : 8 ≤ b
    · interval_cases b
      · exact paid hn (by decide) (by decide) invoices.eight
      · exact paid hn (by decide) (by decide) invoices.nine
      · exact paid hn (by decide) (by decide) invoices.ten
    simp only [Numeric.Prices.invoices,Numeric.book,if_neg hb]
    exact ⟨fun _ _ _ _ => Nat.zero_le _,fun _ _ _ => Nat.zero_le _⟩
  intro b lo top
  apply Wire.block (P:=Bank.Run.Shared.rates) (T:=X) (b:=b) (n:=n) hu (by omega)
  apply Wire.frame
  interval_cases b
  · exact tests.one
  · exact tests.two
  · exact tests.three
  · exact tests.four
  · exact tests.five
  · exact tests.six
  · exact tests.seven
  · exact tests.eight
  · exact tests.nine
  · exact tests.ten

theorem from_loads (valid : Numeric.Lookup.Valid (Twin.prices Bank.Run.Shared.rates))
    (h : ∀ k (i : Fin 28), 7 ≤ i.val+1 → Load (i.val+1) (Event.width k) (numerator k i)) :
    ∀ k (i : Fin 28), 7 ≤ i.val+1 → acrossDates direct k i ≤ directFee k i (numerator k i) :=
  high valid (fun k i hi => cell i.isLt (widthOK k) (h k i hi))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
