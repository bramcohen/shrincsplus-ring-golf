import LateDirectInputs
import Uniform2754ChainLateProofSatDirect
import Uniform2754ChainLateProofDpDirectScalar
import Uniform2754ChainLateProofDpPooledCore

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Reentry.Paired.Forest.Single.Prefix
open Mixed Mixed.Kernel Sat Sat.Numeric
open _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def directPrices : Sat.Numeric.Prices where
  rates := Ending.sliced
  fine n p := Ending.Invoice.ready n p n
  pool n p := Ending.Invoice.readyPool n p n

theorem canonical_eq (u n : ℕ) :
    directPrices.make (Sat.Numeric.Prices.original u) n = Ordered.Census.satSheet u n := by
  funext b c
  rfl

theorem direct_high {N : Fin 3 → Fin 28 → ℕ}
    (caps : SharedCaps N Direct.deck directPrices.invoices)
    (k : Fin 3) (i : Fin 28) (hi : 7 ≤ i.val+1) :
    acrossDates direct k i ≤ directFee k i (N k i) := by
  obtain ⟨ok,fits⟩ := caps k i hi
  have inv := directPrices.invoices_ok (Event.width k) (i.val+1)
  rw [canonical_eq] at inv
  exact Ordered.Census.satDirect k i _ _ ok inv _ fits

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
