import Uniform2754IncompleteD1FundStep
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

theorem successorStep (le : t ≤ j.val) (p : h.requiresMove a c x y b)
    {fee : Fin q → ℕ} {pick : Option (Fin q)} (step : FeeStep h a c x y b fee pick) :
    successorFunds h a c x b (nextFunds h a c x y b fee pick) := by
  obtain ⟨_,clear,keep⟩ := pickFacts h.freshPick pick
  refine ⟨clear,?_⟩
  intro x' y' b' hit
  obtain ⟨fund,act,wait,_⟩ := h.paid x' y' b' hit.1.1 hit.1.2.1
  obtain ⟨_,kept,_,busyEq,_⟩ := turnFacts h.view act wait hit.1.2.2
  have legal : validRoute (j:=j) k (x'.1,fun i => (y' i).1,b') := (rawPositive hit.1.1).1
  have shared := h.sameNext a c le p hit
  obtain ⟨r,tr⟩ := h.track
  rw [act] at tr
  have maskEq : (nextFunds h a c x y b fee pick).mask =
      advanceMask (rowFor k q j.val) t
        ((LateCount.Full.Alive.Prefix.calendar k x' y' b').helpers t) h.funds.mask := by
    rw [←shared.helpEq]
    rfl
  have move := h.actualMove a c le hit
  have mark : splitAt h.funds.mask
      (LateCount.Full.Alive.Prefix.survivors k (dummy x'.1) (fun i => dummy (y' i).1) b' t)
      h.view.marked u.state.marks = marksFor h.view a := by
    unfold LateCount.Full.Alive.Prefix.LoadFamily.marksFor
    rw [h.mask,kept]
    rfl
  refine fund.advance legal le tr maskEq (h.dummyHit a c p hit) keep ?_
    (step.release x' y' b' hit) step.positive (successorBudget h a c p step) ?_ ?_
  · intro i no free
    have off : i ∉ busySet h.view ∪ affected c := by
      rw [busySet,busyEq,←eventLanes hit.2]
      exact fun mem => (mem_union.mp mem).elim free no
    refine ⟨?_,step.same i off⟩
    have outside := fun m => off (mem_union.mpr (.inr m))
    have left := fun m => off (mem_union.mpr (.inl m))
    exact (pinsOff (k:=k) (t:=t) x outside).trans (offTurn a left)
  · dsimp only [sourceTicket,laneTickets]
    rw [move,mark]
    rfl
  dsimp only [sourceTicket,laneTickets]
  rw [move,mark]
  rfl

#print axioms successorStep
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
