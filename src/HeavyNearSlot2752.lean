import HeavyTieOrder2752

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
variable (a : Pick xs ys) (j : Fin 6) (day : Fin m → ℕ)

def NoForced := ∀ p ∈ J, (h p.val.1).forced = fun _ => ∅

def ImmediateGroup :=
  NoForced W k l N f B h T J ∧
  ∀ p ∈ J, ¬ joins k l N x p.val.1.val (names p (pos.marker a)) (day (pos.marker a))

def JoinGroup :=
  ∃ z : Fin 11, day (pos.marker a) = time z ((f z).getD 0) ∧
    ∀ p ∈ J, (h p.val.1).forced = singletonAt (names p (pos.marker a)) z ∧
      joins k l N x p.val.1.val (names p (pos.marker a)) (day (pos.marker a))

structure Marked : Prop where
  early : W.layout.first.val < 36
  date : day (pos.marker a) = W.layout.first.val+1+j.val
  zero : zeros (take W.layout.first.val early x.2) (j.val+1) = true
  named : ∀ p ∈ J, Named p.val.1.val.2.2 j.val (names p (pos.marker a))
  mode : ImmediateGroup W k l N x f B h T J names pos a day ∨
    JoinGroup W k l N x f B h T J names pos a day

variable (group : Marked W k l N x f B h T J names pos a j day)
include group in
theorem mark_early : day (pos.marker a) < 44 := by
  have := group.early
  rw [group.date]
  omega

include group data in
theorem source_at (p : ↥T) (hp : p ∈ J) :
    atSource k (t p) (names p (pos.marker a)) (day (pos.marker a)) := by
  obtain ⟨_,mem⟩ := (data.trial p).residual
  have hr : (Reentry.draw k (unpack q (t p)).2).1 = x := congrFun (mem_filter.mp mem).2.1 (.inl ())
  rw [group.date]
  exact locate k _ W.layout.first.val p.val.1.val.2.2 _ group.early j.isLt
    (by unfold zeroPrefix; rw [hr]; exact group.zero) _ (group.named p hp)
    (data.trial p).good.2.2.2
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.mark_early
#print axioms MarkerTerms.Menus.Book.Run.source_at
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
