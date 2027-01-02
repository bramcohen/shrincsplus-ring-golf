import HeavySiteMenu2752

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
variable {q : ℕ}

def key (u : Term q) : PairKey := (u.1,u.2.1)

def test (u : Term q) (seen : BandSites.Slot → X → Prop) : Code X → Prop
  | .inl (t,U) => ∀ x ∈ U, seen t x
  | .inr b => b = key u

namespace Book
variable (B : Book X) (u : Term q) (seen : BandSites.Slot → X → Prop)

theorem first_score (h : key u ∈ B.choices) :
    score B.scheme (test u seen) (B.menu B.layout.first) = amount B.cells u := by
  have eq : (B.picks B.layout.first).filter (test u seen) = {front (key u)} := by
    ext c
    rw [picks,if_pos rfl,mem_filter,mem_image,mem_singleton]
    constructor
    · rintro ⟨⟨b,_,rfl⟩,pass⟩
      exact congrArg front (show b = key u from pass)
    rintro rfl
    exact ⟨⟨key u,h,rfl⟩,rfl⟩
  change (∑ c ∈ (B.picks B.layout.first).filter (test u seen), B.scheme.wt c) = _
  rw [eq,sum_singleton] <;> rfl

theorem one_pick {t : BandSites.Slot} (diff : t ≠ B.layout.first)
    (U : Finset X) (valid : U ∈ B.layout.model.Mon t)
    (hit : ∀ x ∈ U, seen t x) (cost : 1 ≤ B.layout.coeff t U) :
    Paid.Witness.PaidOne B.scheme (B.menu t) (test u seen) := by
  refine ⟨ordinary t U,?_,hit,cost⟩
  change ordinary t U ∈ B.picks t
  rw [picks,if_neg diff]
  exact mem_image_of_mem _ valid

theorem many_picks {t : BandSites.Slot} (diff : t ≠ B.layout.first)
    (T : Finset (Finset X)) (weight : Finset X → ℚ)
    (valid : ∀ U ∈ T, U ∈ B.layout.model.Mon t)
    (hit : ∀ U ∈ T, ∀ x ∈ U, seen t x)
    (cost : ∀ U ∈ T, weight U ≤ B.layout.coeff t U)
    (paid : 1 ≤ ∑ U ∈ T, weight U) :
    1 ≤ score B.scheme (test u seen) (B.menu t) := by
  refine Paid.Witness.score_many B.scheme (B.menu t) (test u seen) T weight (ordinary t)
    ?_ ?_ paid
  · intro U _ V _ h
    simpa [ordinary] using h
  intro U h
  refine ⟨?_,hit U h,cost U h⟩
  change ordinary t U ∈ B.picks t
  rw [picks,if_neg diff]
  exact mem_image_of_mem _ (valid U h)

theorem owns (first : ∀ b ∈ B.choices, ∀ x ∈ B.footprint b,
    (B.layout.atSite x).role.root = some B.layout.first)
    (t : BandSites.Slot) (c : Code X) (hc : c ∈ (B.menu t).picks)
    (x : X) (hx : x ∈ B.scheme.sites c) : (B.layout.atSite x).role.root = some t := by
  change c ∈ B.picks t at hc
  rw [picks] at hc
  split at hc
  · rename_i eq
    subst t
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    exact first b hb x hx
  obtain ⟨U,hU,rfl⟩ := mem_image.mp hc
  exact B.layout.owner hU hx

end Book
end Menus

end MarkerTerms

#print axioms MarkerTerms.Menus.Book.first_score
#print axioms MarkerTerms.Menus.Book.one_pick
#print axioms MarkerTerms.Menus.Book.many_picks
#print axioms MarkerTerms.Menus.Book.owns
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
