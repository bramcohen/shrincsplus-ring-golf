import Uniform2754HighSourceOrderedEventOrdSourceSkip
import Uniform2754HighSourceOrderedEventOrdSourceBeforePin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem pin_skip (u : Fin 3) (r : Ticket) (j age z : ℕ) (ha : age ≤ 6)
    (hz : z ≤ 64) (a : ℕ) (hs : a ≤ j+1+age) (ht : j+1+age ≤ a+4)
    (f : Value) (n : ℕ) (x : Res) :
    VisitBound.weight (occupied u r j (age,z))
      (fun s => journal u r s f n a x [0,1,2,3]) =
    VisitBound.weight (occupied u r j (age,z))
      (fun s => journal u r s f n (j+1+age) x ([0,1,2,3].drop (j+1+age-a))) := by
  unfold VisitBound.weight
  apply congrArg avg
  funext s
  by_cases hp : occupied u r j (age,z) s
  · simp only [if_pos hp]
    have h := journal_skip u r s f n a x [0,1,2,3] (j+1+age-a)
      (by simp; omega) (fun t hl hu => ⟨before_off u r j age z ha hz s hp (by omega)
        (by omega),before_miss u r j age z ha hz s hp (by omega) (by omega)⟩)
    rw [Nat.add_sub_of_le hs] at h
    exact h
  simp [hp]

#print axioms pin_skip
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
