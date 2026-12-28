import LateDirectAtomBatch
import LateDirectTermRead

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
open Contacts Paths Finset Batch
open _root_.Uniform2754.LateProduct.Fast.Bank
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000

variable {D : Atoms.BankData} {c : ℕ}

theorem record_eq (hc : c < 3) (ok : Agrees D c) (i o neg : Bool) (e l : ℕ) (hl : e+l ≤ 8) :
    Atoms.record D c i o neg e l =
      (baseAt 8 c (8-(e+l)) neg e l i o,storage 8 c (8-(e+l)) neg e l i o) := by
  simp only [Atoms.record,storage,baseAt,batch_eq hc ok,show 8-(e+l)+e+l+1 = 9 by omega]

theorem correct (hc : c < 3) (ok : Agrees D c) :
    Kernel.Sat.Numeric.Diagonal.Correct (Atoms.digit D c) c := by
  intro i o k e l s h hs
  rw [← slicedEq 8 c (by decide) (by omega)]
  simp only [Atoms.digit,Run.arg_eq,record_eq hc ok i o _ e l (by omega)]
  have eq (neg : Bool) := jointRead 8 c k (8-(e+l)) neg e l i o
    (by decide) (by omega) (by omega) s.val (by omega)
  simp only [readShort,Kernel.unpackAt,show 8-(e+l)+e+l+1 = 9 by omega] at eq
  rw [eq false,eq true]
  rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
