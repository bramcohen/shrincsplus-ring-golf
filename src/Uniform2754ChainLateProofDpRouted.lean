import Uniform2754ChainLateProofDpSliceOffer
import Uniform2754ChainLateProofDpActionOutput
import Uniform2754ChainLateProofDpChildMember
import Uniform2754ChainLateProofDpNextHistory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (coarse : Bool) (e : Fin j) (b : Node n j) (s : TurnSlice n) (act : Action n)

def routedOutput :=
  act.output j e.val b.history s.survivors.card s.mode
    (act.newCount (prior b (lowerDate j e.val) e.val))

def routed : Transition n :=
  let V := act.nextLive s.survivors s.joinedSet
  let M := act.mask b.live V (b.history.pending && s.mode = 0)
  ⟨act.newLanes ∪ pairSet b.pair,M,V,act.nextPair,
    nextHistory j e.val coarse b.history b.cell.mask M V (routedOutput e b s act)⟩

theorem route_facts {z : Trace n j} (plan : admissibleStops k x y a r)
    (desc : describes k coarse e.val b x y a z) (eq : encode k x y a = z)
    (past : ∀ u : Fin (j+1), u.val < e.val → z u = b.cell.trace u)
    (masks : ∀ u < e.val, b.cell.mask u = eligibility k x y a u)
    (route : takes k x y a e act)
    (res : Resolution k x y a e.val b.history.pending s.mode s.joinedSet)
    (surv : s.survivors = b.live ∩ retained k x y a (e.val+1)) :
    let g := routed coarse e b s act
    g.restart = restart k x y a e.val ∧ g.live = retained k x y a (e.val+1) ∧
    pairMatches a (e.val+1) g.pair ∧ g.eligible = eligibility k x y a e.val ∧
    routedOutput e b s act = outputAt coarse k x y a e.val ∧
    g.history = stateAt coarse k x y a (e.val+1) := by
  rw [desc.2.1] at surv
  have live := resolved_live plan route res surv
  have mask := takes_mask route res.serves
  rw [←desc.2.1,←live] at mask
  have outEq : routedOutput e b s act = outputAt coarse k x y a e.val := by
    rw [desc.1] at res
    rw [routedOutput,desc.1,prior_eq k desc eq past]
    exact action_output coarse plan route res surv
  refine ⟨?_,live,takes_pair route,mask,outEq,history_of_output masks mask live desc.1 outEq⟩
  change act.newLanes ∪ pairSet b.pair = _
  rw [takes_restart plan route,pair_set_eq desc.2.2.1]

#print axioms route_facts
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
