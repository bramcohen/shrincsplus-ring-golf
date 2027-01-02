import HeavyLogLocal2752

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
structure Required : Prop where
  reads : ∀ p ∈ J, ∀ z a, ∀ i ∈ localBits z (l z) (f z) (Reference.word k x z) (y z) a,
    let g := (h p.val.1).listing.names p.val.2 z a
    InRange u (names p) g (release p) S (start p g) (time z i)
  bonus : ∀ p ∈ J, near = true → ∃ i s,
    InRange u (names p) i (release p) S (start p i) s ∧
    Near k (unpack q (t p)).1 (unpack q (t p)).2 l f
      ((h p.val.1).listing.names p.val.2) i s

theorem record_intervals (lists : PairKey)
    (pos : Positions l N f lists.1 lists.2 m)
    (data : Rows k W.layout.first.val l N x f B h T S v y s d t)
    (read : Decodes k W.layout.first.val l N f B h T J names pos)
    (pl : Placement k W.layout.first.val l N f B h T J names pos)
    (loc : W.Located k l N f B T t b R A J names u)
    (seg : W.Segments k l N x f B h T S y b R A J names u release start)
    (req : W.Required k l N x f B h T S y t b R near A J names u release start)
    (width : u.width = Event.width k) :
    W.Chronology k l N x f B h T S y t b R near A lists J := by
  refine W.chronology_of_visits k l N x f B h T S y t b R near A J names u
    (fun _ _ => false) release start lists pos read ⟨width,?_,?_,?_⟩
  · exact W.local_visits k l N x f B h T S v y s d t b R A J names u release start
      pos data read pl loc seg
  · intro p hp z a i hi
    exact (range_iff _ _ _ _ _ _ _).mpr (req.reads p hp z a i hi)
  intro p hp hn
  obtain ⟨i,r,mem,tag⟩ := req.bonus p hp hn
  exact ⟨i,r,(range_iff _ _ _ _ _ _ _).mpr mem,tag⟩
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.record_intervals
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
