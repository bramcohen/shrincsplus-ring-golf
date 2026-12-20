import Uniform2754HighSourceOrderedEventOrdMarkerRates
import Uniform2754HighSourceOrderedEventOrdActualCoarse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem branch_price (r : Rate) (hz : r.low = 0) (p m j a b c : ℚ)
    (hm : m ≤ p*r.resolve) (hj : j ≤ p*r.arrive) (hb : a ≤ b) (hc : 0 ≤ c) :
    (p-m)*a + m*b + j*c ≤ p * r.active a b c := by
  unfold Rate.active
  rw [hz]
  linarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_right hj hc]

theorem split_weight (K P : Ticket → Prop) (F : Ticket → ℚ) :
    weight K F = weight (fun s => K s ∧ ¬P s) F + weight (fun s => K s ∧ P s) F := by
  unfold weight
  rw [←avgPlus]
  congr 1
  funext s
  by_cases h : P s <;> simp [h]

theorem split_mass (K P : Ticket → Prop) :
    probability (fun s => K s ∧ ¬P s) =
      probability K - probability (fun s => K s ∧ P s) := by
  apply eq_sub_of_add_eq
  exact (prob_parts _ _ _ (fun y => by by_cases h : P y <;> simp [h])
    (fun _ ha hb => ha.2 hb.2)).symm

#print axioms branch_price
#print axioms split_weight
#print axioms split_mass
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
