import Uniform2754HighSourceOrderedEventOrdIntegerInvoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Invoice
variable {D : ℕ} (I : Invoice D) (p : Phase) (q m : ℕ)

theorem checked (k : Fin 3) (b : Fin 11) (B : Marker.Block)
    (hq : 29 ≤ q) (hm : m ≤ 8)
    (hd : 0 < D) (hf : 0 < I.F) (ht : 0 < I.t) (hz : 0 < I.Z) (hu : 0 < I.T)
    (ha : Raw.Available k b p q m I.t I.R I.words)
    (hb : B.Match (block I.miss I.rates hd)) (hs : B.rates.length ≤ 8)
    (he : ∀ d, I.fees d ≤ I.F)
    (hc : ∀ c ≤ 16, I.Check p q m c)
    {v : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) (hv : ∀ i < 16, v i ≤ v (i+1))
    (hw : ∀ i ≤ 16, v i ≤ (I.tail i : ℚ) / I.Z) :
    (B.row p (ratio I.fees I.F)).Checked k b q m (fun i => (I.ceiling i : ℚ) / I.T) v := by
  apply ha.checked hq hm ht B _ _ (I.data p q m) hb hs _ hn hv hw
  · intro c h
    exact input_exact _ _ _ _ _ _ _ _ _ _ _ hd _ q m
      (priceSides_eq p q m c hf I.fees) (hc c h).plus (hc c h).minus
  · intro c h
    simpa only [block,List.length_map] using I.price p q m c (hc c h) hd hf ht hz hu
  intro d
  unfold ratio
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity : (0:ℚ) < I.F),one_mul]
  exact_mod_cast he d

#print axioms checked
end Packed.Markers.Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
