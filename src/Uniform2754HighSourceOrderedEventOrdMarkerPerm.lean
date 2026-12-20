import Uniform2754HighSourceOrderedEventOrdMarkerAdd
import Uniform2754HighSourceOrderedEventOrdMarkerGroup

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

theorem roll_swap (R U : Schedule) (f : Value) (ds es : List (Fin 4)) (s t : State) :
    roll R (roll U f es t) ds s = roll U (roll R f ds s) es t := by
  induction es generalizing t with
  | nil =>
    cases t
    · rfl
    · exact roll_extra R f ds s
    rfl
  | cons d es ih =>
    cases t <;> simp only [roll,tick_active,tick_other,tick_spent,roll_add,roll_move,
      roll_scale,ih]

theorem group_perm {rs us : List Schedule} (h : rs.Perm us) (f : Value) :
    groupPrice f rs = groupPrice f us := by
  induction h with
  | nil => rfl
  | cons R _ ih => rw [groupPrice,groupPrice,ih]
  | swap R U rs => exact roll_swap U R _ _ _ _ _
  | trans _ _ ih hk => exact ih.trans hk

#print axioms group_perm
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
