import HeavySlotSchedule2752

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
open Target
variable (rep p : ↥T)

structure CommonPath (a r : Path) : Prop where
  site : ∀ n, n ≤ 44 → a.site n = r.site n
  dir : ∀ n, n < 44 → a.dir n = r.dir n

include data in
theorem common_path :
    CommonPath (Event.path k (unpack q (t rep)).2) (Event.path k (unpack q (t p)).2) := by
  have h := actual_core W k l N x f B h T S v y s d t data
  constructor
  · intro n hn
    rw [← drawSite k _ _ hn,← drawSite k _ _ hn,h rep,h p]
  intro n hn
  change Event.turn (unpack q (t rep)).2 n = Event.turn (unpack q (t p)).2 n
  rw [← sameDir k _ _ hn,← sameDir k _ _ hn,h rep,h p]

include data in
theorem common_frame :
    firstFrame k (unpack q (t rep)).2 W.layout.first.val =
      firstFrame k (unpack q (t p)).2 W.layout.first.val := by
  have eq := common_path W k l N x f B h T S v y s d t data rep p
  have early := W.layout.first.isLt
  unfold firstFrame Sibling
  rw [eq.site _ early.le,eq.dir _ early]
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.common_path
#print axioms MarkerTerms.Menus.Book.Run.common_frame
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
