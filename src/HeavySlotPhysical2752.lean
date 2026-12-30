import HeavySlotPath2752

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

theorem transport_real {a r : Path} (eq : CommonPath a r) (j : BandSites.Slot)
    (g : BandSites.Site) (real : (Ledger.target a).Realizes j g) :
    (Ledger.target r).Realizes j g := by
  cases role : g.role with
  | direct z | arrival z =>
    simpa only [Sieve.Columns.Target.Realizes,role,Ledger.target,eq.site z.val z.isLt.le,
      eq.dir z.val z.isLt] using real
  | marker z i =>
    simpa only [Sieve.Columns.Target.Realizes,role,Ledger.target,eq.site z.val z.isLt.le,
      eq.dir z.val z.isLt] using real
  | outer z =>
    simpa only [Sieve.Columns.Target.Realizes,role,Ledger.target,eq.site (z.val+1) z.isLt,
      eq.dir z.val z.isLt] using real
  | first z i =>
    simpa only [Sieve.Columns.Target.Realizes,role] using real
  | guard =>
    simpa only [Sieve.Columns.Target.Realizes,role] using real

theorem transport_physical {a r : Path} (eq : CommonPath a r) (j : BandSites.Slot)
    (g : BandSites.Site) (h : Ledger.Physical a j g) :
    Ledger.Physical r j g := by
  refine ⟨transport_real eq j g h.real,?_,?_⟩
  · intro z i role
    simpa only [placed,eq.site z.val z.isLt.le] using h.first z i role
  intro role
  simpa only [distant,role,Role.date,eq.site 44 le_rfl] using h.far role

include data in
theorem physical_at (i : X)
    (real : Ledger.Physical (Event.path k (unpack q (t rep)).2) W.layout.first (W.layout.atSite i)) :
    Ledger.Physical (Event.path k (unpack q (t p)).2) W.layout.first (W.layout.atSite i) :=
  transport_physical (common_path W k l N x f B h T S v y s d t data rep p) _ _ real
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.transport_real
#print axioms MarkerTerms.Menus.Book.Run.transport_physical
#print axioms MarkerTerms.Menus.Book.Run.physical_at
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
