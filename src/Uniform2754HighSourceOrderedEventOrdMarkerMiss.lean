import Uniform2754HighSourceOrderedEventOrdMarkerSeries
import Uniform2754HighSourceOrderedEventOrdMarkerScalar

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker
variable (S : Res) (a : Fees)

def feeProduct (ds : List (Fin 4)) := (ds.map fun d => if S d then a.miss d else 1).prod

theorem fees_basis (f : ℕ → ℚ) (ds : List (Fin 4)) :
    a.applyDays (basis S f) ds = feeProduct S a ds • basis S f := by
  induction ds with
  | nil => simp [Fees.applyDays,feeProduct]
  | cons d ds ih =>
    change a.day d (a.applyDays (basis S f) ds) = _
    rw [ih]
    funext x n
    cases e : S d <;> simp only [feeProduct,List.map_cons,List.prod_cons,Fees.day,Pi.smul_apply,
      smul_eq_mul,basis,through_move,allowBit,e,Bool.false_and,Bool.true_and,
      Bool.false_eq_true,ite_true,ite_false] <;> ring

theorem Block.basis_price (B : Block) (f : ℕ → ℚ) :
    B.weight (basis S f) =
      feeProduct S B.fees [0,1,2,3] * reduce S f B.rates 0 := by
  rw [Block.weight,fees_basis,group_scale,reduce_basis]
  simp [Pi.smul_apply,basis,through_full,allowBit]

#print axioms Block.basis_price
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
