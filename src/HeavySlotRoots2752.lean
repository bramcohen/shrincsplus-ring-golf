import HeavySlotSupport2752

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
open NearArc Target
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
variable (e : Enumerated xs) (small : ∀ z ∈ ys, Contacts.Sieve.Small.inside z)
variable (ord : Fin m ≃ ↥(A ∪ R))
variable (M : Fin 11 → Words.Mask) (cs : List (Code X))
variable (supp : Support W free A M (xs,ys))
include supp

theorem root_sites : RootSites W R A ord (xs,ys) := by
  intro w hw
  exact (supp _ hw).imp_right And.left

theorem root_date (own : W.Owned) (choice : (xs,ys) ∈ W.choices)
    (sink : ∀ g ∈ R, (W.layout.atSite g).role.root = none)
    (w : Fin m) (r : Turn) (rt : (W.layout.atSite (ord w).val).role.root = some r) :
    r = W.layout.first ∨ r.val ∈ Paid.dates W.layout.first.val free M := by
  rcases mem_union.mp (ord w).property with ha|hr
  · rcases supp _ ha with hf|⟨_,a,mem,eq⟩
    · exact .inl (Option.some.inj (rt.symm.trans (own _ choice _ hf)))
    have same := Option.some.inj (rt.symm.trans eq)
    subst a
    by_cases diff : r = W.layout.first
    · exact .inl diff
    exact .inr (paid_turn W free M r mem diff)
  rw [sink _ hr] at rt
  contradiction

theorem avoids_first (ds : Design W l N f y R A pos ord)
    (roles : FirstRoles W l N f R A pos ord) (g : X) (hg : g ∈ A) (i : Fin 8)
    (role : (W.layout.atSite g).role = .marker W.layout.first i) : False := by
  rcases supp g hg with hf|⟨reg,_⟩
  · obtain ⟨w,eq⟩ := ord.surjective ⟨g,mem_union_left _ hg⟩
    have ew : (ord w).val = g := congrArg Subtype.val eq
    obtain ⟨a,ha⟩ := ds.first w (by rw [ew]; exact hf)
    obtain ⟨j,hj,_⟩ := roles a
    rw [ha,ew,role] at hj
    contradiction
  exact reg.1.2 (by rw [role]; rfl)
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.root_sites
#print axioms MarkerTerms.Menus.Book.Run.root_date
#print axioms MarkerTerms.Menus.Book.Run.avoids_first
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
