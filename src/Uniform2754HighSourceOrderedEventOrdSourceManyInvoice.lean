import Uniform2754HighSourceOrderedEventOrdSourcePadMarkers
import Uniform2754HighSourceOrderedEventOrdSourceManyMarkers
import Uniform2754HighSourceOrderedEventOrdMultiIndependent
import Uniform2754HighSourceOrderedEventOrdMarkerMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem many_invoice (k : Fin 3) (r : Ticket) (a : ℕ) (xs : List Helper)
    (B : Marker.Block) (p : Phase) (fee : Fin 4 → ℚ) (rs extra : List Schedule)
    (h : List.Forall₂ (priced k r a) xs rs)
    (hp : (extra ++ rs).Perm B.rates) (hz : ∀ R ∈ extra, ∀ d, (R d).low = 0)
    (w : Mark → ℚ) (v : Value) (hv : Marker.Good v)
    (he : ∀ x n, n ≤ B.rates.length → v x n = w (Marker.Block.pick p x n)) :
    iidValue k r a xs (evaluated (B.fees.applyDays v [0,1,2,3]) (fun _ => false) 0) ≤
      (xs.map (fun j => probability j.keep)).prod * ∑ i, (B.row p fee).mass i * w i := by
  have hn : 0 ≤ (xs.map (fun j => probability j.keep)).prod := by
    apply List.prod_nonneg
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact probNN _
  rw [iid_eq,←(B.expansion p fee w v he).sum]
  have hg := B.fees.apply_good [0,1,2,3] hv
  apply (many_markers k r a h hg _ _).trans
  exact mul_le_mul_of_nonneg_left (pad_perm hg rs extra B.rates hp hz _ _) hn

#print axioms many_invoice
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
