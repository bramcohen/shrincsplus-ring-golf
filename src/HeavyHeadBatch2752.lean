import HeavyHeadDemand2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Contacts.Sieve Contacts.Sieve.Large.Direct.Late
variable (f : View) {x : X → Arc} {a : X → ℚ} {E : Finset X}

structure Bundle (J : Finset X) (x : X → Arc) where
  sets : Finset (Finset Arc)
  xs : Finset Arc → List Arc
  k : Finset Arc → ℕ
  fixed : Finset Arc → Finset X
  F : ∀ S, Finset (Fin (k S) → Marker)
  set_eq : ∀ S ∈ sets, (xs S).toFinset = S
  sub : ∀ S ∈ sets, fixed S ⊆ J
  coords : ∀ S ∈ sets, (fixed S).image x = S
  unique : ∀ S ∈ sets, Set.InjOn x (fixed S)
  minimal : ∀ S ∈ sets, Minimal S
  valid : ∀ S ∈ sets, S ⊆ arcs
  showsSite : ∀ S ∈ sets, ∀ i ∈ fixed S, f.Shows (B.layout.atSite i) (x i)
  zero : ∀ S ∈ sets, (gaps S).card = 0 → k S = 0
  common : ∀ S ∈ sets, ∀ p ∈ F S, B.footprint (xs S,List.ofFn p) ∩ J = fixed S
  small : ∀ S ∈ sets, ∀ p ∈ F S,
    ∃ v : Fin (k S) ≃ ↥(B.footprint (xs S,List.ofFn p) \ J), ∀ j,
      f.Located (Small.age (p j)) (B.layout.atSite (v j)) (p j).2.val
  cover : ∀ b ∈ B.choices, ∃ S ∈ sets, ∃ p ∈ F S, (xs S,List.ofFn p) = b

namespace Bundle
variable {B f} {J : Finset X} (t : B.Bundle f J x)

def tails (S : Finset Arc) := t.fixed S \ Contacts.Sieve.Family.directSet J x

def enum (S : Finset Arc) : Fin (t.tails S).card ≃ ↥(t.tails S) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

theorem member (S : Finset Arc) (hS : S ∈ t.sets) (j : Fin (t.tails S).card) :
    x (t.enum S j) ∈ S := by
  have h := (mem_sdiff.mp (t.enum S j).property).1
  exact t.coords S hS ▸ mem_image_of_mem x h

theorem interior_site (S : Finset Arc) (hS : S ∈ t.sets) (j : Fin (t.tails S).card) :
    Large.interior (x (t.enum S j)) := by
  obtain ⟨mem,out⟩ := mem_sdiff.mp (t.enum S j).property
  by_contra bad
  exact out (mem_filter.mpr ⟨t.sub S hS mem,bad⟩)

def menu : Large.Menu where
  sets := t.sets
  count S := (t.tails S).card
  arc S j := x (t.enum S j)
  inj S hS := by
    intro i j eq
    exact (t.enum S).injective (Subtype.ext (t.unique S hS
      (mem_sdiff.mp (t.enum S i).property).1 (mem_sdiff.mp (t.enum S j).property).1 eq))
  member := t.member
  inside := t.interior_site
end Bundle

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Bundle.member
#print axioms MarkerTerms.Menus.Book.Bundle.interior_site
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
