import HeavyRunFixed2752
import HeavyLogPhysical2752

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
variable (sorted : Monotone u.date) (w : Fin m) (p a : ↥T) (hp : p ∈ J) (ha : a ∈ J)
  (pre : Log.pre w.val (names p) = Log.pre w.val (names a))
variable (loc : W.Located k l N f B T t b R A J names u)

include loc hp in
theorem receiver : receivesAt k (t p) (u.date w) (W.layout.atSite (u.p w).val).point.val := by
  have recv := Ledger.receive_of_role _ _ _ (loc.physical p hp w)
  rw [loc.date]
  refine ⟨decide ((W.layout.atSite (u.p w).val).role = .guard),?_⟩
  simpa only [Ledger.receives,decide_eq_true_eq] using recv

def centralCost (j : Fin m) (r : ↥T) (i : Fin q) :=
  price k (t r) i (u.date j) (W.layout.atSite (u.p j).val).point.val

include data slots read sorted loc in
theorem central_local : Register.Local J names (centralCost W k l N f B T t b R A J names u) := by
  intro j r hr v' hv eq
  funext i
  exact price_eq W k l N x f B h T S v y s d t b R near A J names u data pos read mark
    slots sorted j r v' hr hv eq _ (receiver W k l N f B T t b R A J names u j r hr loc)
      (receiver W k l N f B T t b R A J names u j v' hv loc) i
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.receiver
#print axioms MarkerTerms.Menus.Book.Run.central_local
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
