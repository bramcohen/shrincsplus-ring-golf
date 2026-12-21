import Uniform2754IncompleteD1Promote
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val}
variable (h : LiveFrame k j z t u) (a : TurnCase q) (c : Choice q)
variable {x x' : Ticket} {y y' : Fin q → Ticket} {b b' : Trace q j.val}

theorem LiveFrame.actualMove (le : t ≤ j.val) (p : h.requiresMove a c x y b) :
    physicalMove k (dummy x.1) (fun i => dummy (y i).1) b t = moveFor h.view a h.dates c := by
  obtain ⟨_,act,wait,dates⟩ := h.paid x y b p.1.1 p.1.2.1
  have law : validRoute (j:=j) k (x.1,fun i => (y i).1,b) := (rawPositive p.1.1).1
  have wt : h.view.waiting = waitingAt (dummy x.1) b t := by
    rw [wait]
    cases t <;> rfl
  have m : matchesChoice k t (dummy x.1) (fun i => dummy (y i).1) b c := by
    have hit := p.2
    cases c <;> exact hit
  exact moveFor_eq h.view a h.dates law le act wt dates p.1.2.2 m

theorem LiveFrame.dummyHit (p : h.requiresMove a c x y b) (p' : h.requiresMove a c x' y' b') :
    ∀ i, (h.successor a c x b).H i (dummy (y' i).1) := by
  obtain ⟨fund,_,_,_⟩ := h.paid x' y' b' p'.1.1 p'.1.2.1
  have law : validRoute (j:=j) k (x'.1,fun i => (y' i).1,b') := (rawPositive p'.1.1).1
  have m : matchesChoice k t (dummy x'.1) (fun i => dummy (y' i).1) b' c := by
    have hit := p'.2
    cases c <;> exact hit
  have eq : realized h.view.activeSet h.view.waiting (dummy x'.1)
      (fun i => dummy (y' i).1) t = a := by
    rw [←p'.1.2.2]
    cases h.view.waiting <;> rfl
  have hy : Uniform2754.HighSource.history u.H (fun i => dummy (y' i).1) := fund.hit
  have lanes := (realized_hit h.view.pending (P:=fun _ => True) (x:=dummy x'.1) trivial hy).2
  rw [eq] at lanes
  have dir := (caseJoin p p).1.2.trans (caseJoin p p').1.2.symm
  have same : (Event.path k x).site t = (Event.path k (dummy x'.1)).site t :=
    h.site p.1.2.1.1 p'.1.2.1.1 t le_rfl
  change Uniform2754.HighSource.history
    (LateCount.Full.Alive.Prefix.LoadFamily.pins k t x (a.lanes h.view.waiting u.H h.view.activeSet t) c) (fun i => dummy (y' i).1)
  rw [pinsEq same (show Event.turn x t = Event.turn (dummy x'.1) t from dir)]
  exact pinsHit law lanes _ m

#print axioms LiveFrame.actualMove
#print axioms LiveFrame.dummyHit
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
