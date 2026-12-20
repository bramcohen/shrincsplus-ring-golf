import Uniform2754HighSourceOrderedEventOrdSourceEscort

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem escort_nn (r : Ticket) {f : Value} (hf : Marker.Good f) (n : ℕ)
    (s : Ticket) (t : ℕ) (x : Res) (ds : List (Fin 4)) :
    0 ≤ escort r f n s t x ds := by
  induction ds generalizing t x with
  | nil => exact hf.nn _ _
  | cons d ds ih =>
    rw [escort]
    apply add_nonneg
    · split
      · exact ih _ _
      exact le_rfl
    split
    · exact hf.nn _ _
    exact le_rfl

def carry (r : Ticket) (f : Value) (x : Res) (n a : ℕ)
    (d : Fin 4) (ds : List (Fin 4)) (s : Ticket) :=
  escort r f n s (a+d.val+1) x ds

theorem impact_nn (r : Ticket) {f : Value} (hf : Marker.Good f) (n a : ℕ)
    (x : Res) (P A : Fin 4 → Ticket → Prop) (s : Ticket) (ds : List (Fin 4)) :
    0 ≤ impact f x n P A (carry r f x n a) s ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih =>
    rw [impact]
    refine add_nonneg (add_nonneg ?_ ?_) ih
    · split
      · exact sub_nonneg.mpr (hf.mono (pay_le d x) n)
      exact le_rfl
    split
    · exact escort_nn _ hf _ _ _ _ _
    exact le_rfl

#print axioms impact_nn
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
