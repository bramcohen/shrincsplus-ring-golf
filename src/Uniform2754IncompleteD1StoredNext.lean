import Uniform2754IncompleteD1FundSuccessor
import Uniform2754IncompleteD1ReleaseGap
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

def LiveFrame.newFees := updatedFees h.view a c h.funds.fee
def LiveFrame.newPick := award h.view.waiting c

theorem LiveFrame.storedNext (le : t ≤ j.val) (p : h.requiresMove a c x y b)
    (hit : h.requiresMove a c x' y' b') (i : Fin q)
    (mem : i ∈ touched k x' y' b' t)
    (off : i ∉ busy k x' y' b' (t+1)) :
    Stored k (dummy x'.1) j.val ((h.successor a c x b).H i) (t+1) (h.newFees a c i)
      (i ∈ recipients (j:=j) k (x'.1,fun i => (y' i).1,b')
        (nextFunds h a c x y b (h.newFees a c) (h.newPick c))) := by
  obtain ⟨fund,act,wait,_⟩ := h.paid x' y' b' hit.1.1 hit.1.2.1
  have legal := h.legalMove a c hit
  have inside : i ∈ busySet h.view ∪ affected c := by
    rw [busySet,(turnFacts h.view act wait hit.1.2.2).2.2.2.1,←eventLanes hit.2]
    exact mem_union.mpr (.inr mem)
  have fix := h.fixedNext a c le p i inside
  have lane : (h.successor a c x b).H i (y' i) :=
    (childHit (h.successor a c x b).state (h.successor a c x b).factor p hit legal
      (h.site p.1.2.1.1 hit.1.2.1.1 t le_rfl)).2.1 i
  obtain ⟨rel,covered⟩ := releasedGap h.funds.fee legal act wait hit.1.2.2 hit.2 mem off fix lane
  rcases covered with full|⟨one,discount,pick,big⟩
  · exact storedRelease rel (.inl full)
  have law : validRoute (j:=j) k (x'.1,fun i => (y' i).1,b') := (rawPositive hit.1.1).1
  have disc := (matchingRebate law fund.seen).symm.trans discount
  have awardEq : (nextFunds h a c x y b (h.newFees a c) (h.newPick c)).pick t = some i :=
    (pickFacts h.freshPick (h.newPick c)).1.trans pick
  have eq : h.newFees a c i = 1 := one
  rw [eq]
  exact chosenRelease (x:=dummy x'.1) (y:=fun i => dummy (y' i).1) (tr:=b')
    rel (h.dummyHit a c p hit i) le mem disc big awardEq

#print axioms LiveFrame.storedNext
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
