import Uniform2754HighSourceOrderedEventOrdBillFrame
import Uniform2754HighSourceOrderedEventOrdBillApply

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Fields
variable (a : Fields) (h : a.Valid) (p : Phase)
    (t T : ℕ) (w : Raw.Words) (limit : ℕ → ℕ)

def Uses :=
  ∀ c ≤ 16, ∀ i < 16, ∀ b, a.weights b c i ≠ 0 → a.words c i = w c (mask i)

theorem link (hp : a.p = phaseCode p) (hw : a.Uses w) :
    a.Link (a.invoice h t T w limit) p (a.rates h) :=
  ⟨rfl,hp,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,
    rfl,fun _ => rfl,rfl,rfl,fun _ _ => rfl,hw⟩

theorem window (k : Fin 3) (b : Fin 11) (B : Marker.Block)
    (hp : a.p = phaseCode p) (hw : a.Uses w)
    (hq : 29 ≤ a.q) (hm : a.m ≤ 8)
    (hd : 0 < a.D) (hf : 0 < a.F) (ht : 0 < t) (hu : 0 < T)
    (ha : Raw.Available k b p a.q a.m t a.R w)
    (hb : B.Match (block (a.invoice h t T w limit).miss (List.ofFn (a.rates h)) hd))
    (hs : B.rates.length ≤ 8)
    (he : a.page.rejected 1 limit (a.denom t) = 0)
    {v : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) (hv : ∀ i < 16, v i ≤ v (i+1))
    (hv' : ∀ i ≤ 16, v i ≤ (a.tail i : ℚ)/T) :
    (B.row p (ratio (fun d => a.fees d.val) a.F)).Checked k b a.q a.m
      (fun i => (limit i : ℚ)/T) v := by
  let I := a.invoice h t T w limit
  have hc := a.checks I p (a.link h p t T w limit hp hw) rfl he
  exact I.checked p a.q a.m k b B hq hm hd hf ht hu hu ha hb hs
    (fun d => h.fees _ d.isLt) hc hn hv hv'

#print axioms window
end Packed.Markers.Bill.Fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
