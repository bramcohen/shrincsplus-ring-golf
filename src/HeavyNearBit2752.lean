import HeavyNearSlot2752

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
variable (group : Marked W k l N x f B h T J names pos a j day)
include group

theorem fixed_near :
    ∃ bit, ∀ p ∈ J, direction k (tapes k l N f B T p (names p (pos.marker a)))
      (day (pos.marker a)) = bit := by
  have lt := mark_early W k l N x f B h T J names pos a j day group
  rcases group.mode with ⟨_,no⟩|⟨z,_,yes⟩
  · refine ⟨(routeOf k x).dir (day (pos.marker a)),?_⟩
    intro p hp
    have ne := no p hp
    rw [direction,if_neg lt.ne]
    unfold joins at ne
    change (routeOf k (p.val.1.val.1 (names p (pos.marker a))).1).dir _ = _
    cases lbit : (routeOf k (p.val.1.val.1 (names p (pos.marker a))).1).dir (day (pos.marker a)) <;>
      cases rbit : (routeOf k x).dir (day (pos.marker a)) <;> simp [lbit,rbit] at ne ⊢
  refine ⟨!((routeOf k x).dir (day (pos.marker a))),?_⟩
  intro p hp
  rw [direction,if_neg lt.ne]
  exact (yes p hp).2

include data in
theorem marked_near (p : ↥T) (hp : p ∈ J) :
    Near k (unpack q (t p)).1 (unpack q (t p)).2 l f
      ((h p.val.1).listing.names p.val.2) (names p (pos.marker a)) (day (pos.marker a)) := by
  have src := source_at W k l N x f B h T S v y s d t J names data pos a j day group p hp
  have lt := mark_early W k l N x f B h T J names pos a j day group
  unfold atSource at src
  refine ⟨by rw [src]; exact off_center _ _,?_⟩
  rcases group.mode with ⟨_,no⟩|⟨z,dt,yes⟩
  · obtain ⟨_,mem⟩ := (data.trial p).residual
    have he := (mem_filter.mp mem).2.1
    refine .inl fun hit => no p hp ?_
    exact (joins_iff k (unpack q (t p)).2 l N x p.val.1.val (names p (pos.marker a)) (day (pos.marker a)) (unpack q (t p)).1
      (congrFun he (.inl ())) (congrFun he (.inr (names p (pos.marker a)))) lt).mpr ((enters k _ _ _ src).mp hit)
  have mem : names p (pos.marker a) ∈ (h p.val.1).forced z := by
    rw [(yes p hp).1]
    simp [singletonAt]
  obtain ⟨i,e⟩ := (h p.val.1).forced_name z p.val.2 _ mem
  refine .inr ?_
  intro w lo hi
  unfold time at dt
  have same : w = z := Fin.ext (by omega)
  subst w
  exact ⟨i,e⟩
end Run
end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Run.fixed_near
#print axioms MarkerTerms.Menus.Book.Run.marked_near
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
