import HeavyRecordIndex2752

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

namespace Recovery

variable (l : Timeline) (N : Fin 5) (x : Core k)
variable (f : Setting) (B : Finset (Index k l N q)) (h : ↥B → Reference q k j l f)
  (T : Finset (↥B × Orders l f))

abbrev Rank (z : Fin 11) := Fin ((l z).count.val - compulsory (f z))

def ordinaryName (p : ↥B × Orders l f) (z : Fin 11) (i : Rank l f z) :=
  (h p.1).listing.names p.2 z (.inr (.inl i))

theorem pair_eq (p p' : ↥B × Orders l f) (first : p.1.val = p'.1.val)
    (arrive : ∀ z i, ordinaryName k j l N f B h p z i = ordinaryName k j l N f B h p' z i) :
    p = p' := by
  obtain ⟨u,a⟩ := p
  obtain ⟨w,b⟩ := p'
  have e : u = w := Subtype.ext first
  subst w
  refine Prod.ext rfl ?_
  change a = b
  funext z
  apply Equiv.ext
  intro i
  apply ((h u).arriving z).injective
  exact Subtype.ext (arrive z i)

variable {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)

structure Positions (xs : List Arc) (ys : List Marker) (m : ℕ) where
  marker : Pick xs ys → Fin m
  guard : Fin N.val → Fin m
  entry : ∀ z, Rank l f z → Fin m

def tapes (p : ↥T) := p.val.1.val.1

structure Decodes {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m) : Prop where
  marker : ∀ p ∈ J, encodes xs ys (names p ∘ pos.marker) p.val.1.val.2.2
  guard : ∀ p ∈ J, ∀ i, p.val.1.val.2.1 (.inr i) = names p (pos.guard i)
  entry : ∀ p ∈ J, ∀ z i, ordinaryName k j l N f B h p.val z i = names p (pos.entry z i)
end Recovery

end Paid

end MarkerTerms

#print axioms MarkerTerms.Paid.Recovery.pair_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
