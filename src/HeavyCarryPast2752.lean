import HeavyVisitCover2752
import HeavyLogExclude2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

namespace Paid
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (k : Fin 3) (j : ℕ)

namespace Carry
open _root_.Uniform2752.Spill (hits)

variable {l : Timeline} {f : Setting} (h : Reference q k j l f) (p : Orders l f)
  (z : Fin 11)
variable (g : Reference q k j l f) (p' : Orders l f)

theorem past {x : Core k} {S : Finset (Fin q)} {y : History l f}
    (left : Trace k j h p x S y) (right : Trace k j g p' x S y)
    (forced : ∀ w : Fin 11, w < z → h.forced w = g.forced w)
    (ordinary : ∀ w : Fin 11, w < z → ∀ i : Recovery.Rank l f w,
      h.listing.names p w (.inr (.inl i)) = g.listing.names p' w (.inr (.inl i))) :
    Meeting.initial k h.a h.r z = Meeting.initial k g.a g.r z := by
  have home (m : ℕ) (hm : m < 11) (le : m ≤ z.val) :
      Meeting.initial k h.a h.r ⟨m,hm⟩ = Meeting.initial k g.a g.r ⟨m,hm⟩ := by
    induction m with
    | zero => exact left.start.trans right.start.symm
    | succ m ih =>
      let w : Fin 11 := ⟨m,by omega⟩
      have lt : w < z := le
      have eq : h.listing.names p w = g.listing.names p' w := by
        apply Function.Embedding.ext
        rintro (i|(i|i))
        · exact same_order (h.count_eq w).1.symm (g.count_eq w).1.symm
            (ih w.isLt (by omega)) i
        · exact ordinary w lt i
        exact same_order (h.legal w).size (g.legal w).size (forced w lt) i
      ext i
      rw [left.step w ⟨m+1,hm⟩ rfl i,right.step w ⟨m+1,hm⟩ rfl i,eq]
  exact home z.val z.isLt le_rfl
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.past
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
