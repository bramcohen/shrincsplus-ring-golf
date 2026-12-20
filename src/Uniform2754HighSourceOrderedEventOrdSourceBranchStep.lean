import Uniform2754HighSourceOrderedEventOrdSourceBranchPrice
import Uniform2754HighSourceOrderedEventOrdSourceJoinLog
import Uniform2754HighSourceOrderedEventOrdMarkerGood

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem branch_step (k : Fin 3) (r : Ticket) (t : ℕ) (K : Ticket → Prop)
    (R : Schedule) (hz : ∀ d, (R d).low = 0) {f : Value} (hf : Marker.Good f)
    (d : Fin 4) (ds : List (Fin 4)) (x : Res) (n : ℕ) (F : Ticket → ℚ)
    (hr : probability (fun s => K s ∧ resolves k r s t) ≤ probability K * (R d).resolve)
    (ha : probability (joining k r K t) ≤ probability K * (R d).arrive)
    (hs : weight (continuing k r K t) F ≤ probability (continuing k r K t) *
      roll R f ds .active x n)
    (hj : weight (joining k r K t) F ≤ probability (joining k r K t) *
      roll R f ds .companion x n)
    (hp : weight (fun s => K s ∧ resolves k r s t) F ≤
      probability (fun s => K s ∧ resolves k r s t) * roll R f ds .active (paid d x) n) :
    weight K F ≤ probability K * roll R f (d::ds) .active x n := by
  let P := fun s => resolves k r s t
  let A := fun s => onS k r s (t+1)
  have hm : probability (continuing k r K t) ≤ probability K -
      probability (fun s => K s ∧ resolves k r s t) := by
    rw [←split_mass K (fun s => resolves k r s t)]
    exact probMono fun s h => h.1
  have h := roll_good R hf ds
  have hs' := hs.trans (mul_le_mul_of_nonneg_right hm ((h .active).nn x n))
  rw [split_weight K P,split_weight (fun s => K s ∧ ¬P s) A,add_assoc,add_comm (weight (fun s => (K s ∧ ¬P s) ∧ A s) F),
    ←add_assoc,roll,tick]
  exact (add_le_add (add_le_add hs' hp) hj).trans (branch_price (R d) (hz d) _ _ _ _ _ _
    hr ha ((h .active).mono (pay_le d x) n) ((h .companion).nn x n))

#print axioms branch_step
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
