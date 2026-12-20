import Uniform2754HighSourceOrderedEventOrdSourcePermutation
import Uniform2754HighSourceOrderedEventOrdSourceInvoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem assigned (f : Bill.Fields) (hd : f.D = 2^48)
    {charges : ℕ} (plans : Code.Plans charges) (ha : Code.Plans.Audited plans)
    (c : Code.Clock) (r : Code.Assignment) (v : ℕ → Fin 4 → ℕ) (depth : ℕ)
    (hv : ∀ i < f.m, Targets c (r.site i) (v i))
    (hj : ∀ d < 4, c.column d < 26)
    (hc : ∀ d < 4, chargeTest (chargeQ c d) (Code.field charges 96 (c.column d)))
    (he : r.failures c f plans = 0)
    (t T : ℕ) (w : Raw.Words) (limit : ℕ → ℕ) (hp : 0 < f.D) (h : f.Valid) :
    (window c r.site v f.m depth).Match
      (block (f.invoice h t T w limit).miss (List.ofFn (f.rates h)) hp) := by
  have hh := Code.Assignment.pass he
  exact invoice_match f hd plans ha c r.site v depth hh.sites hv hj hc hh.perm
    (fun i d hd => (hh.rates i d hd).1) (fun i d hd => (hh.rates i d hd).2)
    hh.miss t T w limit hp h

#print axioms assigned
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
