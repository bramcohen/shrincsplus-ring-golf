import Uniform2754HighSourceOrderedEventOrdSourceCellPay
import Uniform2754HighSourceOrderedEventOrdSourceManyInvoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem cell_step (k : Fin 3) (b : Fin 11) (q m c : ℕ) (B : Marker.Block)
    (p : Phase) (fee : Fin 4 → ℚ) (v : ℕ → ℚ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hv : ∀ i ≤ 16, 0 ≤ v i)
    (s : (B.row p fee).Slots k b q m c) (r : Ticket) (xs : List Helper)
    (rs extra : List Schedule)
    (h : List.Forall₂ (priced k r (4*b.val)) xs rs)
    (hp : (extra ++ rs).Perm B.rates) (hz : ∀ R ∈ extra, ∀ d, (R d).low = 0)
    (hx : 0 < (xs.map (fun j => probability j.keep)).prod)
    (value : ℚ)
    (he : (xs.map (fun j => probability j.keep)).prod * value ≤
      iidValue k r (4*b.val) xs (evaluated (B.fees.applyDays
        (fun x t => cellPay k b q B p fee v s.z (Marker.Block.pick p x t))
        [0,1,2,3]) (fun _ => false) 0)) :
    (B.row p fee).MarkerStep k b q m v c value := by
  refine ⟨cellPay k b q B p fee v s.z,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hx
    exact he.trans (many_invoice k r _ xs B p fee rs extra h hp hz _
      _ (cell_good k b q B p fee v s.z hf hv) (fun _ _ _ => rfl))
  intro i _
  refine ⟨s,?_⟩
  unfold cellPay
  rw [mul_div_cancel₀ _ s.positive.ne']

#print axioms cell_step
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
