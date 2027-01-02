import HeavyNearEnd2752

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
open GuardPower.Exchange PhysicalRanks Target.Owners
variable {q : ℕ} (W : Book X) (k : Fin 3) (l : Timeline) (N : Fin 5) (x : Core k)
  (f free : Setting) (B : Finset (Index k l N q))
  (h : ↥B → Reference q k W.layout.first.val l f) (T : Finset (↥B × Orders l f))
  (S : Finset (Fin q)) (v : Data) (y : History l f)
  (s : Source q) (d : Fin N.val → ↥shifts) (t : ↥T → Trials (Fin q))

variable (b : X → ℚ) (R : Finset X) (near : Bool)

open Paid.Recovery
open Paid.Carry
open Visits
variable (A : Finset X) {m : ℕ} (J : Finset ↥T) (names : ↥T → Fin m → Fin q)
  (u : Log.Budget W.allowedEdge b W.edge R A (J.image names))
  (tested : (Fin m → Fin q) → Fin q → Bool)
  (release : ↥T → Fin m → ℕ) (start : ↥T → Fin q → ℕ)
namespace Run
variable (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
variable {xs : List Arc} {ys : List Marker} (pos : Positions l N f xs ys m)
  (read : Decodes k W.layout.first.val l N f B h T J names pos)
  (mark : Option (Fin m))
variable (slots : Slots W k l N f B h T y t b R near A J names u pos mark)
variable (loc : W.Located k l N f B T t b R A J names u)
variable (tab : Table W k l N f B h T t b R A J names u pos)
open Register
variable (I : Uniform2752InteriorBandRates.Inputs)

include loc tab in
theorem position_only (sink : ∀ r ∈ R, (W.layout.atSite r).role.root = none)
    (r : Fin m) (off : ¬ enabled l N f pos mark r) :
    (∃ j, pos.guard j = r ∧ u.date r = 44) ∨
    ((u.p r).val ∈ A ∧ ∃ a, (W.layout.atSite (u.p r).val).role.root = some a) := by
  cases root : (W.layout.atSite (u.p r).val).role.root with
  | some a =>
    refine .inr ⟨?_,a,root⟩
    rcases mem_union.mp (u.p r).property with h|h
    · exact h
    rw [sink _ h] at root
    contradiction
  | none =>
    cases role : (W.layout.atSite (u.p r).val).role <;> rw [role,BandSites.Role.root] at root <;>
      try contradiction
    · rename_i a
      exact False.elim (off (.inr (tab.entries r a role)))
    obtain ⟨j,hj⟩ := tab.guards r role
    exact .inl ⟨j,hj,by rw [loc.date,role,BandSites.Role.date]⟩

include data read slots loc tab in
theorem layout_rules (kind : Status W k l N x f B h T near J names pos mark u.date)
    (sorted : Monotone u.date)
    (sink : ∀ r ∈ R, (W.layout.atSite r).role.root = none)
    (age : ∀ r, mark = some r → ∃ a, u.date r = I.j+1+a ∧ a ≤ if I.triple then 1 else 5) :
    LayoutRules W k l N f B T t b R A J names u pos mark I := by
  refine ⟨strict W k l N x f B h T S v y s d t b R near A J names u data pos read mark slots loc tab sorted,?_,age,
    position_only W k l N f B h T t b R A J names u pos mark loc tab sink⟩
  intro r hr p hp
  rcases kind with ⟨no,_⟩|⟨a,j,mk,_,group⟩
  · rw [no] at hr
    contradiction
  have eq := Option.some.inj (hr.symm.trans mk)
  subst r
  exact source_at W k l N x f B h T S v y s d t J names data pos a j u.date group p hp
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.position_only
#print axioms MarkerTerms.Menus.Book.Run.layout_rules
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
