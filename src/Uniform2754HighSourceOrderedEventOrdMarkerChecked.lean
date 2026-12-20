import Uniform2754HighSourceOrderedEventOrdMarkerPerm
import Uniform2754HighSourceOrderedEventOrdMarkerTail

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Marker.Block

/-- A coordinate uses the common row after matching its markers to
the group's order. The continuation may be bounded column by column. -/
structure Match (B U : Block) : Prop where
  aligned : ∃ rs, B.rates.Perm rs ∧ Groups rs U.rates
  unpaid : U.fees.miss ≤ B.fees.miss

variable (B U : Block) (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
  (q m : ℕ) (u v w : ℕ → ℚ)

theorem checked (h : B.Match U) (hB : B.rates.length ≤ 8)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    (hn : ∀ i ≤ 16, 0 ≤ v i) (hm : ∀ i < 16, v i ≤ v (i+1))
    (hv : ∀ i ≤ 16, v i ≤ w i)
    (hw : ∀ c ≤ 16, U.weight (amount k b p fee q m c w) ≤ u c) :
    (B.row p fee).Checked k b q m u v := by
  refine ⟨B.mass_nn p fee,hf,hn,hm,?_⟩
  intro c hc
  obtain ⟨rs,hr,hu⟩ := h.aligned
  let D : Block := ⟨rs,B.fees⟩
  have he : D.Encloses U := ⟨hu,h.unpaid⟩
  have hd : D.rates.length ≤ 8 := hr.length_eq.symm.trans_le hB
  have eq : B.row p fee = D.row p fee := by
    simp only [row,weight,D,group_perm hr]
  rw [eq]
  exact (compressed k b p fee q m c hd he hf hn hv).trans (hw c hc)

#print axioms checked
end Marker.Block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
