import Uniform2754HighSourceOrderedEventOrdSourceBeforePin
import Uniform2754HighSourceOrderedEventOrdSourceJournal
import Uniform2754HighSourceOrderedEventOrdSourcePadDays

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem pin_early (u : Fin 3) (r : Ticket) (j age z : ℕ) (ha : age ≤ 6)
    (hz : z ≤ 64) (a : ℕ) (hs : a+4 ≤ j+1+age) (ht : j+1+age ≤ a+8)
    {f : Value} (hf : Marker.Good f) (n : ℕ) (x : Res)
    (R : Schedule) (hzero : ∀ d, (R d).low = 0) :
    VisitBound.weight (occupied u r j (age,z))
      (fun s => journal u r s f n a x [0,1,2,3]) ≤
      probability (occupied u r j (age,z)) * roll R f [0,1,2,3] .active x n := by
  have he : VisitBound.weight (occupied u r j (age,z))
      (fun s => journal u r s f n a x [0,1,2,3]) =
      VisitBound.weight (occupied u r j (age,z)) (fun _ => f x n) := by
    unfold VisitBound.weight
    apply congrArg avg
    funext s
    by_cases hp : occupied u r j (age,z) s
    · simp only [if_pos hp]
      apply quiet_journal _ _ _ _ _ _ _ _
        (before_off u r j age z ha hz s hp (by omega) (by omega))
      intro t hl hu
      simp only [List.length_cons,List.length_nil] at hu
      exact ⟨before_miss u r j age z ha hz s hp (by omega) (by omega),
        before_off u r j age z ha hz s hp (by omega) (by omega)⟩
    simp [hp]
  rw [he,weight_const]
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  exact pad_dates R hzero hf (ds := []) (ts := [0,1,2,3]) ⟨[0,1,2,3],rfl⟩ x n

#print axioms pin_early
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
