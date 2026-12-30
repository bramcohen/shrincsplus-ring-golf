import HeavyRunLead2752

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

def center (trial : Trials (Fin q)) (i : Fin q) (r : ℕ) :=
  (Event.path k ((unpack q trial).1 i)).site r = (Event.path k (unpack q trial).2).site r

include data in
theorem initial (p : ↥T) (i : Fin q) (c : center k (t p) i 0) : i ∈ S := by
  obtain ⟨_,hr⟩ := (data.trial p).residual
  have same := (h p.val.1).same_of_core (data.ref _) (mem_filter.mp hr).2.1
  rw [← start_eq k W.layout.first.val _ x S (data.ref p.val.1)
    (data.supported _ p.val.1.property)]
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,
    ((h p.val.1).site same 0 (by omega) i).mpr c⟩⟩

include data in
theorem participant (p : ↥T) (i : Fin q) (z : Fin 11) (r : ℕ) (hr : r ≤ 4)
    (c : center k (t p) i (4*z.val+r)) :
    ∃ a, (h p.val.1).listing.names p.val.2 z a = i := by
  obtain ⟨_,hw⟩ := (data.trial p).residual
  have same := (h p.val.1).same_of_core (data.ref _) (mem_filter.mp hw).2.1
  have hi := ((h p.val.1).site same (4*z.val+r) (by omega) i).mpr c
  have mem := Meeting.present (Event.tapes k (h p.val.1).a) (Event.path k (h p.val.1).r)
    (4*z.val) (l:=i) (i:=r) hr hi
  obtain ⟨a,e⟩ := ((h p.val.1).order z p.val.2).surjective ⟨i,mem⟩
  exact ⟨a,congrArg Subtype.val e⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.initial
#print axioms MarkerTerms.Menus.Book.Run.participant
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
