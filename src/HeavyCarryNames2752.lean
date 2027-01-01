import HeavyCarryStep2752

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

theorem same_order {m : ℕ} {A B : Finset (Fin q)} (ha : A.card = m) (hb : B.card = m)
    (e : A = B) (i : Fin m) :
    (Meeting.listOfCard A ha i).val = (Meeting.listOfCard B hb i).val := by
  subst B
  rfl

def Ordinary := ∀ z, ∀ i : Recovery.Rank l f z,
  h.listing.names p z (.inr (.inl i)) = g.listing.names p' z (.inr (.inl i))

theorem block_eq (forced : h.forced = g.forced) (ordinary : Ordinary k j h p g p')
    (home : Meeting.initial k h.a h.r z = Meeting.initial k g.a g.r z) :
    h.listing.names p z = g.listing.names p' z := by
  apply Function.Embedding.ext
  rintro (i|(i|i))
  · exact same_order (h.count_eq z).1.symm (g.count_eq z).1.symm home i
  · exact ordinary z i
  exact same_order (h.legal z).size (g.legal z).size (congrFun forced z) i

theorem names_eq {x : Core k} {S : Finset (Fin q)} {y : History l f}
    (left : Trace k j h p x S y) (right : Trace k j g p' x S y)
    (forced : h.forced = g.forced) (ordinary : Ordinary k j h p g p') :
    h.listing.names p = g.listing.names p' := by
  have home (m : ℕ) (hm : m < 11) :
      Meeting.initial k h.a h.r ⟨m,hm⟩ = Meeting.initial k g.a g.r ⟨m,hm⟩ := by
    induction m with
    | zero => exact left.start.trans right.start.symm
    | succ m ih =>
      let w : Fin 11 := ⟨m,by omega⟩
      have eq := block_eq k j h p w g p' forced ordinary (ih w.isLt)
      ext i
      rw [left.step w ⟨m+1,hm⟩ rfl i,right.step w ⟨m+1,hm⟩ rfl i,eq]
  exact funext fun z => block_eq k j h p z g p' forced ordinary (home z.val z.isLt)
end Carry

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Carry.same_order
#print axioms MarkerTerms.Paid.Carry.block_eq
#print axioms MarkerTerms.Paid.Carry.names_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
