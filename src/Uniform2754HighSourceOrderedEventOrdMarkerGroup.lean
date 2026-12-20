import Uniform2754HighSourceOrderedEventOrdMarkerUpper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker

def groupPrice (f : Value) : List Schedule → Value
  | [] => f
  | R :: rs => roll R (groupPrice f rs) [0,1,2,3] .active

theorem group_good {f : Value} (h : Good f) (rs : List Schedule) : Good (groupPrice f rs) := by
  induction rs with
  | nil => exact h
  | cons R rs ih => exact roll_good R ih [0,1,2,3] .active

def Groups (rs us : List Schedule) :=
  List.Forall₂ (fun R U => ∀ d, (R d).Encloses (U d)) rs us

theorem group_upper {f g : Value} (hg : Good g) (le : f ≤ g) {rs us : List Schedule}
    (h : Groups rs us) : groupPrice f rs ≤ groupPrice g us := by
  unfold Groups at h
  induction h with
  | nil => exact le
  | @cons R U rs us hr _ ih =>
    exact roll_upper [0,1,2,3] hr (group_good hg us) ih .active

#print axioms group_upper
end Marker
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
