import HeavySiteSchedule2752
import HeavyHeadTriple2752
import Uniform2752InteriorBandRank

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

abbrev principal := B.root B.layout.first

def mass (b : PairKey) := B.scheme.wt (front b)

theorem pair_sum (F : Finset X → ℚ) :
    (∑ U ∈ (Head.model B.principal).Mon 0, B.principal.coeff U * F U) =
      ∑ b ∈ B.choices, B.mass b * F (B.footprint b) := by
  change (∑ U ∈ univ.filter (fun U => B.principal.coeff U ≠ 0),
    B.principal.coeff U * F U) = _
  have e : (∑ U ∈ univ.filter (fun U => B.principal.coeff U ≠ 0),
      B.principal.coeff U * F U) = ∑ U, B.principal.coeff U * F U := by
    apply sum_subset (filter_subset _ _)
    intro U hu no
    have z : B.principal.coeff U = 0 := by
      by_contra nz
      exact no (mem_filter.mpr ⟨hu,nz⟩)
    rw [z,zero_mul]
  rw [e]
  refine (Donor.Codes.regroup B.scheme (B.menu B.layout.first) F).trans ?_
  change (∑ c ∈ B.picks B.layout.first, B.scheme.wt c * F (B.scheme.sites c)) = _
  have inj : Function.Injective (front (X := X)) := fun _ _ h => Sum.inr.inj h
  rw [picks,if_pos rfl,sum_image inj.injOn]
  rfl

theorem pair_of_support {U : Finset X} (h : U ∈ (Head.model B.principal).Mon 0) :
    ∃ b ∈ B.choices, B.footprint b = U := by
  have nz : B.principal.coeff U ≠ 0 := (mem_filter.mp h).2
  by_contra no
  apply nz
  change (∑ c ∈ B.picks B.layout.first with B.scheme.sites c = U, B.scheme.wt c) = 0
  rw [picks,if_pos rfl]
  apply sum_eq_zero
  intro c hc
  obtain ⟨hc,eq⟩ := mem_filter.mp hc
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  exact (no ⟨b,hb,eq⟩).elim

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.pair_sum
#print axioms MarkerTerms.Menus.Book.pair_of_support
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
