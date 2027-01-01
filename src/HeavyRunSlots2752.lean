import HeavyRunReserve2752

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

def enabled (w : Fin m) := mark = some w ∨ ∃ z i, pos.entry z i = w

def finish (p : ↥T) (w : Fin m) :=
  if enabled l N f pos mark w then endAt (center k (t p) (names p w)) (u.date w+1)
  else u.date w

structure Slots : Prop where
  limit : ∀ w, u.date w ≤ 45
  ordinary : ∀ z i, u.date (pos.entry z i) = time z (prior ((y z).2 (.inr (.inl i))).1)
  forced : ∀ p ∈ J, ∀ z i, ∃ w, mark = some w ∧
    names p w = (h p.val.1).listing.names p.val.2 z (.inr (.inr i)) ∧
    u.date w = time z ((f z).getD 0)
  early : ∀ w, mark = some w → u.date w < 44
  fixed : ∀ w, mark = some w → ∀ p ∈ J, ∃ bit, ∀ a ∈ J, names a = names p →
    direction k (tapes k l N f B T a (names p w)) (u.date w) = bit
  bonus : near = true → ∀ p ∈ J, ∃ w, mark = some w ∧
    Near k (unpack q (t p)).1 (unpack q (t p)).2 l f
      ((h p.val.1).listing.names p.val.2) (names p w) (u.date w)

theorem start_val (p : ↥T) (i : Fin q) (z : Fin 11) (j : Fin 4)
    (a : Lane (l z) (f z))
    (obs : Observed k (unpack q (t p)).1 (unpack q (t p)).2 z i
      (Reference.word k x z) ((y z).2 a))
    (off : ¬ center k (t p) i (time z j)) (on : center k (t p) i (time z j+1)) :
    ((y z).2 a).1 = enter j := by
  have lo := (Meeting.interval_iff _ _ _ _ _ obs.1 j.val (by omega)).not.mp off
  rw [time,Nat.add_assoc] at on
  have hi := (Meeting.interval_iff _ _ _ _ _ obs.1 (j.val+1) (by omega)).mp on
  apply Fin.ext
  rw [enter,Fin.val_succ]
  omega
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.start_val
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
