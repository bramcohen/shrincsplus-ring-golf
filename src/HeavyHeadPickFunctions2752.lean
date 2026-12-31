import HeavyHeadPickLot2752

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
namespace Picks
variable (k : Fin 3) (r : Ticket) (J : Finset X) (x : X → Arc)
  (b : PairKey) (e : Pick b.1 b.2 ≃ ↥(B.footprint b))
variable (D : X → ℕ) (n : List Arc → ℕ) (fixed : List Arc → Finset X)
variable (lot : Lot B k r J x D)
variable (size : Uniform B J n fixed)

def vectors (S : Finset Arc) :=
  univ.filter (fun p : Fin (n (ordered S)) → Marker => (ordered S,List.ofFn p) ∈ B.choices)

theorem vector_of (ys : List Marker) (m : ℕ) (eq : ys.length = m) :
    ∃ p : Fin m → Marker, List.ofFn p = ys := by
  subst m
  exact ⟨ys.get,List.ofFn_get _⟩

include lot size in
theorem cover (b : PairKey) (hb : b ∈ B.choices) :
    ∃ S ∈ sets B, ∃ p ∈ vectors B n S, (ordered S,List.ofFn p) = b := by
  refine ⟨b.1.toFinset,mem_image_of_mem _ hb,?_⟩
  have eq := canon B k r J x D lot b hb
  obtain ⟨p,hp⟩ := vector_of b.2 (n (ordered b.1.toFinset)) (by rw [eq]; exact size.length b hb)
  have pair : (ordered b.1.toFinset,List.ofFn p) = b := Prod.ext eq hp
  exact ⟨p,mem_filter.mpr ⟨mem_univ _,pair.symm ▸ hb⟩,pair⟩

include lot in
theorem small_vector (S : Finset Arc) (p : Fin (n (ordered S)) → Marker)
    (hp : p ∈ vectors B n S) :
    ∃ w : Fin (n (ordered S)) ≃ ↥(B.footprint (ordered S,List.ofFn p) \ J), ∀ i,
      (view B k r).Located (Small.age (p i)) (B.layout.atSite (w i).val) (p i).2.val := by
  obtain ⟨e,h,_⟩ := lot (ordered S,List.ofFn p) (mem_filter.mp hp).2
  obtain ⟨w,hw⟩ := small_equiv B k r J x _ e h
  let g := finCongr (show n (ordered S) = (List.ofFn p).length by simp)
  refine ⟨g.trans w,fun i => ?_⟩
  have at_i : (List.ofFn p).get (g i) = p i := by simp [g]
  have loc := hw (g i)
  change (view B k r).Located (Small.age ((List.ofFn p).get (g i)))
    (B.layout.atSite (w (g i)).val) ((List.ofFn p).get (g i)).2.val at loc
  rw [at_i] at loc
  exact loc
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.vector_of
#print axioms MarkerTerms.Menus.Book.Picks.cover
#print axioms MarkerTerms.Menus.Book.Picks.small_vector
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
