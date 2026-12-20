import Uniform2754HighSourceOrderedEventOrdSourceDifference
import Uniform2754HighSourceOrderedEventOrdMarkerPay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem full_complementary (p : Phase) (fee : Fin 4 → ℚ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (v : ℕ → ℚ) (hv : ∀ i ≤ 16, 0 ≤ v i) (l : List Outcome) :
    Complementary (fun x n => fullPay p (safe p x) fee v n l) := by
  let a := fun (i : Fin 4) (b : Bool) =>
    bitPrice p fee i (collected (safe p (fun _ => b)) l i)
  have hm : ∀ i b, a i b ≤ a i true := by
    intro i b
    exact bit_le p fee hf (x := fun _ => b) (y := fun _ => true) (by
      intro j
      change b ≤ true
      cases b <;> decide) l i
  exact factors_complementary a (fun i _ => bit_nn p fee hf i _) hm
    (fun n => v (min 16 (n + companions l))) (fun _ => hv _ (min_le_left _ _))

#print axioms full_complementary
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
