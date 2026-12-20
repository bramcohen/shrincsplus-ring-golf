import Uniform2754HighSourceOrderedEventOrdSourceHistoryStep
import Uniform2754HighSourceOrderedEventOrdSourceFixedPay

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

theorem history_invoice (k : Fin 3) (b : Fin 11) (q m c : ℕ) (B : Marker.Block)
    (p : Phase) (fee : Fin 4 → ℚ) (v : ℕ → ℚ)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1) (hv : ∀ i ≤ 16, 0 ≤ v i)
    (s : (B.row p fee).Slots k b q m c) (F : Population s.n → ℚ)
    (h : ∀ z, jointCell k b s.z z → ∃ (xs : List Helper) (rs extra : List Schedule),
      List.Forall₂ (priced k z.1 (4*b.val)) xs rs ∧
      (extra ++ rs).Perm B.rates ∧ (∀ R ∈ extra, ∀ d, (R d).low = 0) ∧
      0 < (xs.map (fun j => probability j.keep)).prod ∧
      (xs.map (fun j => probability j.keep)).prod * F z ≤
        iidValue k z.1 (4*b.val) xs (evaluated
          (B.fees.applyDays (fixedPay k b q B p fee v z) [0,1,2,3]) (fun _ => false) 0))
    (value : ℚ) (he : probability (jointCell k b s.z) * value ≤
      VisitBound.weight (jointCell k b s.z) F) :
    (B.row p fee).MarkerStep k b q m v c value := by
  apply step_by_history _ _ _ _ _ _ v s F _ value he
  intro z hz
  obtain ⟨xs,rs,extra,hr,hp,hl,hx,hi⟩ := h z hz
  exact fixed_invoice k b q B p fee v z hf hv xs rs extra hr hp hl hx _ hi

#print axioms history_invoice
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
