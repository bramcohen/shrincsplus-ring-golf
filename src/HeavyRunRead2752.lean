import HeavyRunCenter2752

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

theorem coordinate (r : ℕ) (hr : r < 44) : ∃ z a, time z a = r := by
  refine ⟨⟨r/4,by omega⟩,⟨r%4,by omega⟩,?_⟩
  change 4*(r/4)+r%4 = r
  omega

include data in
theorem local_read (p : ↥T) (i : Fin q) (r : ℕ) (hr : r < 44) (c : center k (t p) i r) :
    ∃ (z : Fin 11) (a : Lane (l z) (f z)) (j : Fin 4),
      (h p.val.1).listing.names p.val.2 z a = i ∧ time z j = r ∧
      j ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a := by
  obtain ⟨z,j,rfl⟩ := coordinate r hr
  obtain ⟨a,e⟩ := participant W k l N x f B h T S v y s d t data p i z j.val (by omega) c
  refine ⟨z,a,j,e,rfl,?_⟩
  have obs := (data.trial p).observed z a
  rw [e] at obs
  have bounds := (Meeting.interval_iff _ _ _ _ _ obs.1 j.val (by omega)).mp c
  change ((y z).2 a).1.val ≤ j.val ∧ j.val ≤
    Read.stop ((y z).2 a).1 (Meeting.bits (Event.turn (unpack q (t p)).2) (4*z.val))
      (Meeting.bits (Event.turn ((unpack q (t p)).1 i)) (4*z.val)) at bounds
  rw [obs.2.1,← Read.stop_eq obs.2.2] at bounds
  have mem : j ∈ Read.reads ((y z).2 a).1 (Reference.word k x z) ((y z).2 a).2.2 :=
    mem_filter.mpr ⟨mem_univ _,bounds⟩
  unfold localBits requested
  dsimp only
  split
  · exact mem_insert_of_mem mem
  exact mem
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.coordinate
#print axioms MarkerTerms.Menus.Book.Run.local_read
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
