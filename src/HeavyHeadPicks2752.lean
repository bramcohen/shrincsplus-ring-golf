import HeavyHeadCanonical2752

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

structure Fits : Prop where
  enum : Enumerated b.1
  inside_all : ∀ z ∈ b.2, Small.inside z
  roles : ∀ a, ∃ i, (B.layout.atSite (e a).val).role = .first B.layout.first i ∧
    i.val = pickAge b.1 b.2 a
  frames : ∀ a, (firstFrame k r B.layout.first.val).atSite (pickAge b.1 b.2 a)
    (B.layout.atSite (e a).val).point (1024+coordX b.1 b.2 a)
  left : ∀ i, (e (.inl i)).val ∈ J
  right : ∀ i, (e (.inr i)).val ∉ J
  arc : ∀ i, x (e (.inl i)).val = b.1.get i

abbrev view := Destination.view (Event.path k r) B.layout.first

theorem frame_eq :
    (view B k r).s = ((firstFrame k r B.layout.first.val).site.val : ℤ) := by
  simp only [view,Destination.view,firstFrame,Sibling,Ledger.target,Sieve.Columns.Target.sibling,
    Geometry.child,step]
  omega

variable (h : Fits B k r J x b e)
include h

theorem large (i : Fin b.1.length) :
    (view B k r).Shows (B.layout.atSite (e (.inl i)).val) (b.1.get i) := by
  obtain ⟨a,role,age⟩ := h.roles (.inl i)
  have eq : a = (⟨(b.1.get i).1.val,by omega⟩ : Fin 9) := Fin.ext age
  refine ⟨role.trans (congrArg (Role.first B.layout.first) eq),?_⟩
  rw [frame_eq]
  exact h.frames (.inl i)

theorem small (i : Fin b.2.length) :
    (view B k r).Located (Small.age (b.2.get i)) (B.layout.atSite (e (.inr i)).val)
      (b.2.get i).2.val := by
  obtain ⟨a,role,age⟩ := h.roles (.inr i)
  have eq : a = Small.age (b.2.get i) := Fin.ext age
  refine ⟨role.trans (congrArg (Role.first B.layout.first) eq),?_,?_⟩
  · change 0 < ((b.2.get i).2.val : ℤ) ∧ ((b.2.get i).2.val : ℤ) < (2:ℤ)^(6+(b.2.get i).1.val)
    have hi := h.inside_all _ (List.get_mem b.2 i)
    unfold Small.inside at hi
    exact_mod_cast hi
  rw [frame_eq]
  exact h.frames (.inr i)
end Picks

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Picks.frame_eq
#print axioms MarkerTerms.Menus.Book.Picks.large
#print axioms MarkerTerms.Menus.Book.Picks.small
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
