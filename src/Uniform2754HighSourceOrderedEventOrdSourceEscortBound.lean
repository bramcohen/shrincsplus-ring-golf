import Uniform2754HighSourceOrderedEventOrdSourceEscort

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem escort_bound (R : Schedule) (k : Fin 3) (r : Ticket) {f : Value} (hf : Marker.Good f)
    (n : ℕ) (t : ℕ) (x : Res) (ds : List (Fin 4)) (ht : t + ds.length ≤ 46)
    (H : Ticket → Prop) (he : Exposed k t H) :
    weight H (fun s => escort r f n s t x ds) ≤
      probability H * roll R f ds .companion x n := by
  induction ds generalizing t x H with
  | nil => simp [escort,roll,weight_const]
  | cons d ds ih =>
    rw [List.length_cons] at ht
    have hu : t < 46 := by omega
    simp only [escort,roll,tick]
    apply ticket_half k hu he (Event.turn r t) _
      (roll R f ds .companion (paid d x) n)
    · exact ih (t+1) (paid d x) (by omega) _
        ((he.later (Nat.le_succ t)).both (exposedDir k hu _))
    apply le_trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (spent_bound R hf n (paid d x) ds)) (by norm_num))
    apply le_mul_of_one_le_left _ (R d).scale_ge
    exact div_nonneg (add_nonneg ((roll_good R hf ds .companion).nn _ _)
      ((roll_good R hf ds .spent).nn _ _)) (by norm_num)

#print axioms escort_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
