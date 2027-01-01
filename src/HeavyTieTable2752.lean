import HeavyEqualTests2752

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
open BandSites (Slot Role)
open Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)

def Regular (site : BandSites.Site) (j : Slot) :=
  (∃ t, Tips.Anchor site.role t) ∧ site.role.root ≠ some j

def EndCase (p : ↥T) (w : Fin m) (i : Fin 9) :=
  i.val < 6 ∧ ∃ hj : W.layout.first.val < 36,
    (NearArc.zeroPrefix k (unpack q (t p)).2 W.layout.first.val hj (i.val+1) ∧
      Near k (unpack q (t p)).1 (unpack q (t p)).2 l f
        ((h p.val.1).listing.names p.val.2) (names p w) (u.date w)) ∨
    ∃ a ≤ i.val, ∃ j : Slot, j.val = W.layout.first.val+1+a ∧
      firstOne (take W.layout.first.val hj (Reentry.draw k (unpack q (t p)).2).1.2) a = true ∧
      ∀ r, (W.layout.atSite (u.p r).val).role.root ≠ some j

def Front (p : ↥T) (w : Fin m) :=
  ∃ i : Fin 9, (W.layout.atSite (u.p w).val).role = .first W.layout.first i ∧
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ size i.val ∧
      (firstFrame k (unpack q (t p)).2 W.layout.first.val).atSite i.val
        (W.layout.atSite (u.p w).val).point (1024+z) ∧
      (i.val = 8 → 0 < z) ∧
      (z = size i.val → EndCase W k l N f B h T t b R A J names u p w i)

structure Table : Prop where
  split : ∀ p ∈ J, ∀ w, (W.layout.atSite (u.p w).val).role = .guard ∨
    Front W k l N f B h T t b R A J names u p w ∨ Regular (W.layout.atSite (u.p w).val) W.layout.first
  guards : ∀ w, (W.layout.atSite (u.p w).val).role = .guard → ∃ j, pos.guard j = w
  markers : ∀ w i, (W.layout.atSite (u.p w).val).role = .first W.layout.first i → ∃ j, pos.marker j = w
  entries : ∀ w a, (W.layout.atSite (u.p w).val).role = .arrival a → ∃ z i, pos.entry z i = w
  unique : ∀ r w, Regular (W.layout.atSite (u.p r).val) W.layout.first →
    (W.layout.atSite (u.p r).val).role.root ≠ none → (W.layout.atSite (u.p r).val) = (W.layout.atSite (u.p w).val) → r = w
  safe : ∀ p ∈ J, ∀ w, Tips.Interior44 (Event.path k (unpack q (t p)).2) (W.layout.atSite (u.p w).val)

theorem front_age (p : ↥T) (w : Fin m) (fr : Front W k l N f B h T t b R A J names u p w) :
    Tips.Front44 k (unpack q (t p)).2 W.layout.first (W.layout.atSite (u.p w).val) := by
  obtain ⟨i,role,z,_,hi,pin,lo,last⟩ := fr
  intro j eq age
  rw [role] at eq
  have e := (Role.first.inj eq).2
  subst j
  refine ⟨z,lo age,lt_of_le_of_ne hi ?_,pin⟩
  intro h
  have := (last h).1
  omega
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.front_age
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
