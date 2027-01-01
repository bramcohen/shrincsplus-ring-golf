import HeavySlotTarget2752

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
variable (ord : Fin m ≃ ↥(A ∪ R))
open Sequence

theorem arrival_pin (p : Path) (j : BandSites.Slot) (site : BandSites.Site)
    (real : Ledger.Physical p j site) (a : BandSites.Slot) (role : site.role = .arrival a) :
    site.point = source (p.site site.role.date) (p.dir site.role.date) := by
  have e := real.real
  unfold Sieve.Columns.Target.Realizes at e
  rw [role] at e
  change Geometry.same site.point.val ((p.site a.val).val + 1024 + (p.dir a.val).toNat : ℤ) at e
  rw [role,BandSites.Role.date]
  apply Fin.ext
  unfold Geometry.same at e
  change site.point.val = ((p.site a.val).val + 1024 + (p.dir a.val).toNat) % 2049
  omega

include data in
theorem arrival_hit (p : ↥T) (z : Fin 11) (i : Paid.Recovery.Rank l f z)
    (dates : EntryDates W l N f y R A pos ord)
    (real : Ledger.Physical (Event.path k (unpack q (t p)).2) W.layout.first
      (W.layout.atSite (ord (pos.entry z i)).val))
    (role : ∃ a, (W.layout.atSite (ord (pos.entry z i)).val).role = .arrival a) :
    Hits W k l N f B T t R A ord p (pos.entry z i)
      (ordinaryName k W.layout.first.val l N f B h p.val z i) := by
  let a : Lane (l z) (f z) := .inr (.inl i)
  have start := ordinary_prior k v z (l z) (f z) _ (y z) a ((data.trial p).ok z) rfl
  have hit := (entry_bit k _ _ _ _ _ _ ((data.trial p).observed z a) _ start).1
  obtain ⟨_,ne,on⟩ := mem_filter.mp hit
  rw [Path.follows,Path.follows] at on
  have src := (requiredSource ne on).1
  obtain ⟨j,hj⟩ := role
  have dt := dates z i
  unfold Register.site at dt
  rw [Hits,arrival_pin _ _ _ real j hj,dt]
  exact src
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.arrival_pin
#print axioms MarkerTerms.Menus.Book.Run.arrival_hit
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
