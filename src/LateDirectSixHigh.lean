import LateDirectOpening
import LateDirectBillOrder
import LateDirectSixBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Numeric Numeric.Lookup Tags
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 16000

structure Cell (R : Numeric.Lookup.Rates) (u n N : ℕ) (T : Tape) : Prop where
  invoices : ∀ b, b ≤ 10 → PageBelow n (directPrices.invoices n b) (T.bill b)
  pages : ∀ b, 1 ≤ b → b ≤ 10 →
    Passed R (sharedWidth u b) b n (T.bound u n (b+1)) (T.bill b)
      (T.short R u n (b+1)) (T.slots b)
  root : T.test R u n N = true

theorem high {R : Numeric.Lookup.Rates} (val : Numeric.Lookup.Valid R)
    (tests : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      ∃ T, Cell R (Event.width k) (i.val+1) (numerator k i) T)
    (k : Fin 3) (i : Fin 28) (hi : 7 ≤ i.val+1) :
    acrossDates direct k i ≤ directFee k i (numerator k i) := by
  refine direct_high (Tape.caps val ?_) k i hi
  intro x j h
  obtain ⟨T,ok⟩ := tests x j h
  exact ⟨T,⟨fun _ _ hb => book_ordered j.isLt hb,fun b _ _ => book_free _ b,
    fun _ _ hb => book_zero _ hb,fun b _ hb => ok.invoices b hb,ok.pages⟩,
    ok.invoices 0 (by decide),ok.root⟩

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
