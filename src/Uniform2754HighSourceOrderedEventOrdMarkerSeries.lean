import Uniform2754HighSourceOrderedEventOrdMarkerBlock
import Uniform2754HighSourceOrderedEventOrdMarkerAdd

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

theorem group_add (rs : List Schedule) (f g : Value) :
    groupPrice (f+g) rs = groupPrice f rs + groupPrice g rs := by
  induction rs with
  | nil => rfl
  | cons R rs ih => rw [groupPrice,ih,roll_add,groupPrice,groupPrice]

theorem group_scale (rs : List Schedule) (a : ℚ) (f : Value) :
    groupPrice (a • f) rs = a • groupPrice f rs := by
  induction rs with
  | nil => rfl
  | cons R rs ih => rw [groupPrice,ih,roll_scale,groupPrice]

theorem fee_add (A : Fees) (ds : List (Fin 4)) (f g : Value) :
    A.applyDays (f+g) ds = A.applyDays f ds + A.applyDays g ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change A.day d (A.applyDays (f+g) ds) = A.day d (A.applyDays f ds) + A.day d (A.applyDays g ds)
    rw [ih]
    funext x n
    simp only [Fees.day,Pi.add_apply]
    ring

def Block.sumMap (B : Block) : Value →+ ℚ :=
  AddMonoidHom.mk' B.weight (by
    intro f g
    rw [Block.weight,fee_add,group_add]
    rfl)

theorem Block.weight_sum {α : Type} [Fintype α] (B : Block) (f : α → Value) :
    B.weight (∑ a, f a) = ∑ a, B.weight (f a) := map_sum B.sumMap f univ

#print axioms Block.weight_sum
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
