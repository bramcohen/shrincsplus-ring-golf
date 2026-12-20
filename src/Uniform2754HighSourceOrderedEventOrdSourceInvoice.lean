import Uniform2754HighSourceOrderedEventOrdSourceMatch
import Uniform2754HighSourceOrderedEventOrdBillFrame

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem invoice_match (f : Bill.Fields) (hd : f.D = 2^48)
    {charges : ℕ} (plans : Code.Plans charges) (ha : Code.Plans.Audited plans)
    (c : Code.Clock) (a : ℕ → Code.Site) (v : ℕ → Fin 4 → ℕ) (depth : ℕ)
    (hs : ∀ i < f.m, Admissible (a i)) (hv : ∀ i < f.m, Targets c (a i) (v i))
    (hj : ∀ d < 4, c.column d < 26)
    (hc : ∀ d < 4, chargeTest (chargeQ c d) (Code.field charges 96 (c.column d)))
    (e : Equiv.Perm (Fin f.m))
    (hr : ∀ i, ∀ d < 4, c.rate d (a (e i).val) false ≤ f.alpha i.val d)
    (hb : ∀ i, ∀ d < 4, c.rate d (a (e i).val) true ≤ f.beta i.val d)
    (hw : ∀ d < 4, f.miss d ≤ c.unpaid plans a f.m d)
    (t T : ℕ) (w : Raw.Words) (limit : ℕ → ℕ) (hp : 0 < f.D) (h : f.Valid) :
    (window c a v f.m depth).Match
      (block (f.invoice h t T w limit).miss (List.ofFn (f.rates h)) hp) := by
  cases f with
  | mk D m p q alpha beta miss F fees R B tail words =>
    change D = 2^48 at hd
    subst D
    apply matched plans ha c a v m depth hs hv hj hc e
    · exact fun _ _ => rfl
    · exact fun i d => hr i _ d.isLt
    · exact fun i d => hb i _ d.isLt
    · exact fun d => hw _ d.isLt

#print axioms invoice_match
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
