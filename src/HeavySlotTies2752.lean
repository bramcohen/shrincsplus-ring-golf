import HeavySlotGround2752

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
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ)
open Sequence
variable (g : Ground W k l N x f free B h T S v y s d t R near A J (xs:=xs) (ys:=ys) M cs I D)
variable (ds : Design W l N f y R A pos ord)
  (roles : FirstRoles W l N f R A pos ord)
  (pins : ∀ p ∈ J, Pins W k l N f B T t R A pos ord p)

include g ds roles pins in
theorem ledger_table
    (pick : Chosen W k l N x f free B h T R near A J names pos mark ord g.early)
    (deny : Fin m → ↥T → Finset (Fin q)) (base : Register.Base W J names I D A R ord deny) :
    Table W k l N f B h T t (Ledger.basis I W.layout D) R A J names base.zero.install pos := by
  have supp := support W k l N f free B T t A J M cs g.ok g.rows g.live
  have roots := root_sites W free R A ord M supp
  have bd := chosen_boundary W k l N x f free B h T t (Ledger.basis I W.layout D) R near A J
    names base.zero.install pos mark M g.early pick (fun _ => rfl) g.own g.choice g.sink supp
  refine table_of_design W k l N x f B h T S v y s d t (Ledger.basis I W.layout D) R A J names
    base.zero.install g.data pos g.enum g.inside_all ds roles roots bd pins ?_ ?_
  · intro r w reg eq
    exact ord.injective (Subtype.ext (g.unique _ (ord r).property _ (ord w).property reg eq))
  intro p hp w
  exact safe_slots W k l N f free B T y t R A J pos ord M cs g.own g.sink g.ok g.rows
    g.live ds roles p (g.grid p hp) w
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.ledger_table
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
