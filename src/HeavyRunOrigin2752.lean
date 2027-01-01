import HeavyRunTape2752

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

include data in
theorem home (p : ↥T) (i : Fin q) (hi : i ∈ S) : center k (t p) i 0 := by
  obtain ⟨_,hr⟩ := (data.trial p).residual
  have same := (h p.val.1).same_of_core (data.ref _) (mem_filter.mp hr).2.1
  rw [← start_eq k W.layout.first.val _ x S (data.ref p.val.1)
    (data.supported _ p.val.1.property)] at hi
  exact ((h p.val.1).site same 0 (by omega) i).mp
    (mem_filter.mp (mem_filter.mp hi).2).2

include data read slots in
theorem on_entry (p : ↥T) (hp : p ∈ J) (z : Fin 11) (i : Paid.Recovery.Rank l f z) :
    center k (t p) (names p (pos.entry z i)) (u.date (pos.entry z i)+1) := by
  let a : Lane (l z) (f z) := .inr (.inl i)
  have start := ordinary_prior k v z (l z) (f z) _ (y z) a ((data.trial p).ok z) rfl
  have hit := (entry_bit k _ _ _ _ _ _ ((data.trial p).observed z a) _ start).1
  rw [slots.ordinary,← read.entry p hp z i]
  exact (mem_filter.mp hit).2.2

include data read slots in
theorem only_mark (p : ↥T) (hp : p ∈ J) (r : Fin m) (hr : enabled l N f pos mark r)
    (off : ¬ center k (t p) (names p r) (u.date r+1)) : mark = some r := by
  rcases hr with eq|⟨z,i,rfl⟩
  · exact eq
  exact False.elim (off (on_entry W k l N x f B h T S v y s d t b R near A J names u
    data pos read mark slots p hp z i))
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.home
#print axioms MarkerTerms.Menus.Book.Run.on_entry
#print axioms MarkerTerms.Menus.Book.Run.only_mark
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
