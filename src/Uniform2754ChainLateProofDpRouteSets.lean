import Uniform2754ChainLateProofDpRoute
import Uniform2754ChainLateProofDpShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}

def Action.newLanes : Action n → Finset (Fin n)
  | .single i _ _ => {i}
  | _ => ∅

def Action.nextPair : Action n → Option (Bool → Fin n)
  | .duo q => some q
  | _ => none

def Action.started (act : Action n) := act.newLanes ∪ pairSet act.nextPair

variable {d : Fin j} {act : Action n}

theorem takes_fresh (h : takes k x y a d act) : fresh k x y a d.val = act.newLanes := by
  cases act <;> exact h.1

theorem takes_pair (h : takes k x y a d act) : pairMatches a (d.val+1) act.nextPair := by
  intro q
  have eq : (∃ e : Fin j, e.val+1 = d.val+1 ∧ a e = .inr q) ↔ a d = .inr q := by
    constructor
    · rintro ⟨e,m,hq⟩
      rwa [show d = e from Fin.ext (Nat.succ.inj m.symm)]
    · exact fun m => ⟨d,rfl,m⟩
  rw [eq]
  cases act with
  | idle => exact iff_of_false (by simp [Action.nextPair]) (fun m => h.2 ⟨q,m⟩)
  | single i center hit => simp [Action.nextPair,h.2.1]
  | duo p => simp [Action.nextPair,h.2]

theorem takes_restart (plan : admissibleStops k x y a r) (h : takes k x y a d act) :
    restart k x y a d.val = act.newLanes ∪ pending a d.val := by
  rw [←takes_fresh h,fresh,sdiff_union_of_subset (pending_subset plan _)]

theorem takes_count (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    {l : ℕ} (lo : l ≤ d.val) :
    counted k x y a l (d.val+1) = counted k x y a l d.val ∪ act.started := by
  rw [counted_step plan d lo,takes_fresh h,Action.started,pair_set_eq (takes_pair h),union_assoc]

#print axioms takes_count
#print axioms takes_restart
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
