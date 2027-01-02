import Uniform2754ChainLateProofTraceServe
import Uniform2754ChainLateProofDpShape
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}

inductive Action (n : ℕ) where
  | idle
  | single (i : Fin n) (center hit : Bool)
  | duo (q : Bool → Fin n)

def takes (k : Fin 3) (x : Ticket) (y : Bucket n) (a : Schedule n j) (d : Fin j) :
    Action n → Prop
  | .idle => fresh k x y a d.val = ∅ ∧ ¬∃ q, a d = .inr q
  | .single i center hit => fresh k x y a d.val = {i} ∧ a d = .inl (i,hit) ∧
      (center = true ↔ together k x (y i) d.val)
  | .duo q => fresh k x y a d.val = ∅ ∧ a d = .inr q

theorem takes_some (plan : admissibleStops k x y a r) (d : Fin j) :
    ∃ act, takes k x y a d act := by
  by_cases empty : fresh k x y a d.val = ∅
  · by_cases pair : ∃ q, a d = .inr q
    · obtain ⟨q,h⟩ := pair
      exact ⟨.duo q,empty,h⟩
    · exact ⟨.idle,empty,pair⟩
  obtain ⟨i,m⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨e,s,hit,h⟩ := fresh_direct plan m
  have eq := Fin.ext s
  subst e
  refine ⟨.single i (decide (together k x (y i) d.val)) hit,?_,h,by simp⟩
  ext l
  rw [mem_singleton]
  exact ⟨fun hl => card_le_one.mp (fresh_count plan d.val) l hl i m,fun e => e.symm ▸ m⟩

theorem idle_reason (plan : admissibleStops k x y a r) (d : Fin j)
    (idle : takes k x y a d .idle) : grant k x a d.val ∨ (retained k x y a d.val).card ≠ 0 := by
  cases eq : a d with
  | inr q => exact (idle.2 ⟨q,eq⟩).elim
  | inl s =>
    obtain ⟨i,hit⟩ := s
    by_cases m : i ∈ retained k x y a d.val
    · exact .inr (card_pos.mpr ⟨i,m⟩).ne'
    left
    apply servedPending plan eq
    by_contra off
    have mem : i ∈ fresh k x y a d.val := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,.single d hit eq,m⟩,off⟩
    rw [idle.1] at mem
    exact notMem_empty _ mem

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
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

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
