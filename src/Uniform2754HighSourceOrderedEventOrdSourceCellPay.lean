import Uniform2754HighSourceOrderedEventOrdMarkerMass
import Uniform2754HighSourceOrderedEventOrdMarkerPay
import Uniform2754HighSourceOrderedEventOrdWindowStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

variable (k : Fin 3) (b : Fin 11) (q : ℕ) (B : Marker.Block) (p : Phase)
  (fee : Fin 4 → ℚ) (v : ℕ → ℚ) {n : ℕ} (z : Population n)

def cellPay (i : Mark) : ℚ :=
  VisitBound.weight (jointCell k b z) (evaluate k b ((B.row p fee).plan q v i)) /
    probability (jointCell k b z)

theorem picked_pay (x : Res) (t : ℕ) :
    ((B.row p fee).plan q v (Marker.Block.pick p x t)).pay =
      fullPay p (safe p x) fee v (min 8 t) := by
  cases p with
  | none => exact (full_none _ _ _ _).symm
  | some d => exact (full_front _ _ _ _ d).symm

theorem cell_good (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hv : ∀ i ≤ 16, 0 ≤ v i) :
    Marker.Good (fun x t => cellPay k b q B p fee v z (Marker.Block.pick p x t)) := by
  constructor
  · intro x t
    apply div_nonneg _ (probNN _)
    have he := weight_const (jointCell k b z) 0
    rw [mul_zero] at he
    rw [←he]
    apply avgMono
    intro w
    unfold evaluate
    rw [picked_pay]
    split
    · exact mul_nonneg (prod_nonneg fun i _ => bit_nn p fee hf i _) (hv _ (min_le_left _ _))
    exact le_rfl
  intro x y h t
  apply div_le_div_of_nonneg_right _ (probNN _)
  apply avgMono
  intro w
  unfold evaluate
  rw [picked_pay,picked_pay]
  split
  · exact pay_le_pay p fee hf h hv (fun _ _ => le_rfl) _ _
  exact le_rfl

#print axioms cell_good
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
