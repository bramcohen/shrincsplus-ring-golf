import Uniform2754HighSourceOrderedEventOrdBillGroup
import Uniform2754HighSourceOrderedEventOrdBillAvailable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Bill.Fields
variable (a : Fields)

theorem linked (p : Phase) (k : Fin 3) (b : Fin 11) (t T : ℕ)
    (limit : ℕ → ℕ) (B : Marker.Block)
    (hp : a.p = phaseCode p)
    (hq : 29 ≤ a.q) (hm : a.m ≤ 8)
    (hd : 0 < a.D) (hf : 0 < a.F) (ht : 0 < t) (hu : 0 < T)
    (ha : Profile (Raw.representative b.val) (Raw.skip k b) a.p a.q a.m t a.R a.words)
    (hb : ∀ h : a.Valid, B.Match
      (block (a.invoice h t T (liftWords a.words) limit).miss (List.ofFn (a.rates h)) hd))
    (hs : B.rates.length ≤ 8)
    (he : a.defects t limit = 0)
    {v : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) (hv : ∀ i < 16, v i ≤ v (i+1))
    (hv' : ∀ i ≤ 16, v i ≤ (a.tail i : ℚ)/T) :
    (B.row p (ratio (fun d => a.fees d.val) a.F)).Checked k b a.q a.m
      (fun i => (limit i : ℚ)/T) v ∧ (∀ i < 16, limit i ≤ limit (i+1)) := by
  rw [defects,Nat.add_eq_zero_iff,Nat.add_eq_zero_iff] at he
  have h := a.valid he.1.1
  have hw : a.Uses (liftWords a.words) := fun c _ i hi _ _ =>
    (lift_mask a.words c i hi).symm
  rw [hp] at ha
  exact ⟨a.window h p t T _ limit k b B hp hw hq hm hd hf ht hu (available ha)
    (hb h) hs he.2 hn hv hv',monotone_ok he.1.2⟩

#print axioms linked
end Packed.Markers.Bill.Fields
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
