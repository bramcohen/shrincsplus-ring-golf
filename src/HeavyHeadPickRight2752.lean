import HeavyHeadPickLeft2752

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
variable (h : Fits B k r J x b e)

def rightMap (fit : Fits B k r J x b e) (i : Fin b.2.length) :
    ↥(B.footprint b \ J) :=
  ⟨(e (.inr i)).val,mem_sdiff.mpr ⟨(e (.inr i)).property,fit.right i⟩⟩

include h in
theorem right_bijective : Function.Bijective (rightMap B k r J x b e h) := by
  constructor
  · intro i j eq
    have same : e (.inr i) = e (.inr j) := Subtype.ext (congrArg Subtype.val eq)
    exact Sum.inr.inj (e.injective same)
  intro i
  obtain ⟨mem,out⟩ := mem_sdiff.mp i.property
  obtain ⟨a,eq⟩ := e.surjective ⟨i.val,mem⟩
  rcases a with j|j
  · have hj := h.left j
    rw [eq] at hj
    exact (out hj).elim
  exact ⟨j,Subtype.ext (congrArg Subtype.val eq)⟩

include h in
theorem small_equiv :
    ∃ w : Fin b.2.length ≃ ↥(B.footprint b \ J), ∀ i,
      (view B k r).Located (Small.age (b.2.get i)) (B.layout.atSite (w i).val) (b.2.get i).2.val :=
  ⟨Equiv.ofBijective _ (right_bijective B k r J x b e h),small B k r J x b e h⟩

include h in
theorem all_large (empty : b.2 = []) : B.footprint b ∩ J = B.footprint b := by
  apply inter_eq_left.mpr
  intro i hi
  obtain ⟨a,eq⟩ := e.surjective ⟨i,hi⟩
  rcases a with j|j
  · have hj := h.left j
    rw [eq] at hj
    exact hj
  have := j.isLt
  rw [empty,List.length_nil] at this
  omega
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.right_bijective
#print axioms MarkerTerms.Menus.Book.Picks.small_equiv
#print axioms MarkerTerms.Menus.Book.Picks.all_large
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
