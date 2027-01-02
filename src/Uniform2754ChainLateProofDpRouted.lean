import Uniform2754ChainLateProofDpSchedule
import Uniform2754ChainLateProofDpEvaluate
import Uniform2754ChainLateProofDpAdmission
import Uniform2754ChainLateProofDpRestart
import Uniform2754ChainLateProofTraceSplit
import Uniform2754ChainLateProofDpRouteOutput
import Uniform2754ChainLateProofDpWeightPair
import Uniform2754ChainLateProofDpPrefixWords
import Uniform2754ChainLateProofDpChild
import Uniform2754ChainLateProofDpShape
import Uniform2754ChainLateProofDpSliceOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def outputAt (coarse : Bool) (k : Fin 3) (x : Ticket) (y : Bucket n)
    (a : Schedule n j) (t : ℕ) : Output :=
  let next := stateAt coarse k x y a (t+1)
  ⟨next.live,next.pending,next.count,next.flags,
    testCode (retained k x y a t) (retained k x y a (t+1)) (eligibility k x y a t)⟩

theorem evaluate_schedule (plan : admissibleStops k x y a r) {t : ℕ} (ht : t < j)
    (coarse : Bool) {price : List ℕ → List ℕ → ℕ → Bool → ℚ}
    (hp : Prices j (eligibility k x y a) price) (cont : Hist → ℚ) :
    let A := eligibility k x y a
    let C := retained k x y a t
    let V := retained k x y a (t+1)
    evaluateSet j t coarse price cont (stateAt coarse k x y a t)
        A C (C ∩ V) (outputAt coarse k x y a t) =
      closeCost j A t * cont (stateAt coarse k x y a (t+1)) := by
  have valid : ∀ u < t, ∀ i ∈ eligibility k x y a u, reached k x (y i) a i (u+1) :=
    fun _ h => eligible_seen (lt_trans h ht)
  dsimp only
  rw [evaluate_next ht hp _ _ _ _ inter_subset_left (tracked_survivors plan t valid)
    (eligible_update plan ht.le) rfl,←state_bucket]
  rfl

end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
open CensusDp

variable (z : Trace n j) (d : Fin (j+1))

theorem active_iff :
    dayActive z d.val ↔ (z d).1.card ≠ 0 ∨ (z d).2.card ≠ 0 := by
  simp only [dayActive,decide_eq_true_eq,seen,mem_union,←Nat.pos_iff_ne_zero,
    card_pos,Finset.Nonempty]
  constructor
  · rintro ⟨i,h,m|m⟩
    · exact .inl ⟨i,m⟩
    · exact .inr ⟨i,m⟩
  · rintro (⟨i,m⟩|⟨i,m⟩)
    · exact ⟨i,d.isLt,.inl m⟩
    · exact ⟨i,d.isLt,.inr m⟩

theorem extra_iff (center : ∀ i ∈ (z d).1, together k x (y i) d.val) :
    dayExtra k x y z d.val ↔ ∃ i ∈ (z d).2, 1 < rawFactor k x (y i) j (d.val+1) := by
  simp only [dayExtra,decide_eq_true_eq,seen,mem_union]
  constructor
  · rintro ⟨i,⟨h,m|m⟩,lt⟩
    · rw [Ranked.retained_unit (center i m)] at lt
      exact (lt_irrefl _ lt).elim
    · exact ⟨i,m,lt⟩
  · rintro ⟨i,m,lt⟩
    exact ⟨i,⟨d.isLt,.inr m⟩,lt⟩

theorem flags_step (extra direct : Bool)
    (ex : extra = dayExtra k x y z d.val)
    (act : (z d).2.card ≠ 0 ∨ forming z d.val ↔ extra ∨ direct) :
    stepFlags (startDate j) (CensusDp.base j) d.val (z d).1.card
      (flagsAt k x y z d.val) extra direct = flagsAt k x y z (d.val+1) := by
  subst extra
  unfold flagsAt
  rw [record]
  simp only [stepFlags,ne_eq,not_true_eq_false,false_or,flagDay,Bool.or_eq_true,decide_eq_true_eq,active_iff,or_assoc,
    show ¬(z d).2.card = 0 ∨ forming z d.val ↔ _ from act]
  congr 1
  apply propext
  tauto

end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
open CensusDp
variable {r : Fin n → ℕ}

theorem forming_iff (plan : admissibleStops k x y a r) (d : Fin j) :
    forming (encode k x y a) d.val ↔ ∃ q, a d = .inr q := by
  constructor
  · rintro ⟨h,big⟩
    change 1 < (restart k x y a (d.val+1)).card at big
    obtain ⟨e,m,p⟩ := (pending_iff plan _).mp big
    rwa [show d = e from Fin.ext (Nat.succ.inj m.symm)]
  · intro p
    exact ⟨Nat.succ_lt_succ d.isLt,(pending_iff plan _).mpr ⟨d,rfl,p⟩⟩

theorem flags_schedule (plan : admissibleStops k x y a r) (d : Fin j)
    (extra active : Bool) (ex : extra = dayExtra k x y (encode k x y a) d.val)
    (act : (restart k x y a d.val).card ≠ 0 ∨ (∃ q, a d = .inr q) ↔ extra ∨ active) :
    stepFlags (startDate j) (CensusDp.base j) d.val (retained k x y a d.val).card
      (flagsAt k x y (encode k x y a) d.val) extra active =
        flagsAt k x y (encode k x y a) (d.val+1) := by
  refine flags_step (encode k x y a) d.castSucc extra active ex ?_
  rw [Fin.val_castSucc,forming_iff plan d]
  exact act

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
open CensusDp

theorem pending_extra (plan : admissibleStops k x y a r) {t : ℕ}
    (mem : (pending a t).Nonempty) :
    ∃ i ∈ restart k x y a t, 1 < rawFactor k x (y i) j (t+1) := by
  obtain ⟨i,hi⟩ := mem
  obtain ⟨d,rfl,q,p,_⟩ := pending_mem.mp hi
  let b := !(Event.turn x d.val)
  have test := plan.1 d
  rw [p,positiveAt] at test
  refine ⟨q b,(pairRestart plan d p).2 b |>.2,?_⟩
  rw [pendingFee j (test b).1 (test b).2]
  exact outer_extra _ _ _

variable {d : Fin j} {act : Action n} {pend : Bool}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (pe : pend = true ↔ (pending a d.val).Nonempty)
include plan h pe

theorem takes_extra :
    act.hasExtra pend = dayExtra k x y (encode k x y a) d.val := by
  have ex : dayExtra k x y (encode k x y a) d.val ↔
      ∃ i ∈ restart k x y a d.val, 1 < rawFactor k x (y i) j (d.val+1) :=
    extra_iff (encode k x y a) d.castSucc (fun i m => (mem_filter.mp m).2.2)
  apply Bool.eq_iff_iff.mpr
  rw [ex]
  cases pend
  · have empty := not_nonempty_iff_eq_empty.mp (fun m => Bool.false_ne_true (pe.mpr m))
    rw [takes_restart plan h,empty,union_empty]
    cases act with
    | idle => simp [Action.hasExtra,Action.newLanes]
    | duo q => simp [Action.hasExtra,Action.newLanes]
    | single i c u =>
      have test := plan.1 d
      rw [h.2.1,positiveAt] at test
      have fee := (direct_result j test.1 c h.2.2).2
      cases c <;> cases u <;> norm_num [Action.hasExtra,Action.newLanes,fee]
  · exact iff_of_true (by cases act <;> simp [Action.hasExtra]) (pending_extra plan (pe.mp rfl))

theorem takes_active :
    (restart k x y a d.val).card ≠ 0 ∨ (∃ q, a d = .inr q) ↔
      act.hasExtra pend ∨ act.active := by
  rw [takes_restart plan h]
  cases act with
  | idle =>
    simp only [Action.newLanes,empty_union,h.2,or_false,Action.hasExtra,Action.active,
      Bool.false_eq_true,←Nat.pos_iff_ne_zero,card_pos,pe]
  | single i c u =>
    exact iff_of_true (.inl (card_pos.mpr ⟨i,mem_union.mpr (.inl (mem_singleton_self _))⟩).ne')
      (.inr rfl)
  | duo q => exact iff_of_true (.inr ⟨q,h.2⟩) (.inr rfl)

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
open CensusDp

theorem pending_size {t : ℕ} (plan : admissibleStops k x y a r) :
    (1 < (restart k x y a t).card) ↔ (pending a t).Nonempty := by
  rw [pending_iff plan t]
  constructor
  · rintro ⟨d,e,q,h⟩
    exact ⟨q false,pending_mem.mpr ⟨d,e,q,h,false,rfl⟩⟩
  · rintro ⟨i,m⟩
    obtain ⟨d,e,q,h,_⟩ := pending_mem.mp m
    exact ⟨d,e,q,h⟩

theorem action_pending {d : Fin j} {act : Action n}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act) :
    act.nextPair.isSome = decide (1 < (restart k x y a (d.val+1)).card) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,pending_iff plan _,Option.isSome_iff_exists]
  constructor
  · rintro ⟨q,eq⟩
    obtain ⟨e,s,p⟩ := (takes_pair h q).mp eq
    exact ⟨e,s,q,p⟩
  · rintro ⟨e,s,q,p⟩
    exact ⟨q,(takes_pair h q).mpr ⟨e,s,p⟩⟩

theorem action_flags {d : Fin j} {act : Action n} {pend : Bool}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (pe : pend = true ↔ (pending a d.val).Nonempty) :
    stepFlags (startDate j) (CensusDp.base j) d.val (retained k x y a d.val).card
      (flagsAt k x y (encode k x y a) d.val) (act.hasExtra pend) act.active =
        flagsAt k x y (encode k x y a) (d.val+1) :=
  flags_schedule plan d _ _ (takes_extra plan h pe) (takes_active plan h pe)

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
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp


def nextHistory (j t : ℕ) (coarse : Bool) (h : Hist) (A : ℕ → Finset (Fin n))
    (M V : Finset (Fin n)) (o : Output) : Hist :=
  let B := fun u => if u = t then M else A u
  ⟨o.live,o.pending,o.count,o.flags,liveList B ((t+1)/4) (t+1) V,
    deadList B ((t+1)/4) (t+1) V,resetBucket j t coarse h⟩

theorem history_of_output {t : ℕ} {coarse : Bool} {h : Hist}
    {A : ℕ → Finset (Fin n)} {M V : Finset (Fin n)} {o : Output}
    (past : ∀ u < t, A u = eligibility k x y a u)
    (today : M = eligibility k x y a t) (live : V = retained k x y a (t+1))
    (prev : h = stateAt coarse k x y a t) (outcome : o = outputAt coarse k x y a t) :
    nextHistory j t coarse h A M V o = stateAt coarse k x y a (t+1) := by
  have eq : ∀ u < t+1, (if u = t then M else A u) = eligibility k x y a u := by
    intro u hu
    split
    next e => subst u; exact today
    next => exact past u (by omega)
  obtain ⟨l,d⟩ := prefix_lists (A:=fun u => if u = t then M else A u) eq ((t+1)/4) V
  unfold nextHistory
  dsimp only
  rw [l,d,live,prev,outcome,←state_bucket]
  rfl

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
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

theorem prefix_swap (x : Ticket) (u : Vector11) {t : ℕ} (ht : t ≤ 44) :
    pathPrefix k x t = pathPrefix k (rerank k x u) t := by
  funext v
  apply propext
  unfold pathPrefix
  exact ⟨fun h i m => (h i m).trans (swapSite k x u i (m.trans ht)).symm,
    fun h i m => (h i m).trans (swapSite k x u i (m.trans ht))⟩

variable {t : ℕ} {b : Node n j} {coarse : Bool} {a : Schedule n j}
    {x : Ticket} {y : Bucket n} {z : Trace n j}

theorem lane_next (early : t < j) (g : Transition n) (eq : encode k x y a = z)
    (desc : describes k coarse t b x y a z) (pend : pending a t ⊆ restart k x y a t)
    (rest : g.restart = restart k x y a t) (live : g.live = retained k x y a (t+1))
    (pair : pairMatches a (t+1) g.pair) (i : Fin n) :
    (if i ∈ revealed b g then pathPrefix k (y i) (t+1) else b.cell.lane i) =
      if i ∈ g.live ∪ pending a (t+1) then pathPrefix k (y i) (t+1)
      else inactive k x (y i) (previous z i (t+1)) := by
  have seen_iff : seen z i (t+1) ↔ i ∈ b.live ∪ g.restart := by
    rw [seen,←eq,desc.2.1,rest]
    exact ⟨fun h => h.choose_spec,fun h => ⟨by omega,h⟩⟩
  rw [revealed,pair_set_eq pair]
  by_cases m : i ∈ g.live ∪ pending a (t+1)
  · rw [if_pos m,if_pos]
    rcases mem_union.mp m with l|p
    · rw [live] at l
      rw [desc.2.1,rest]
      exact mem_union.mpr (.inl (next_iff.mp (mem_filter.mp l).2.1))
    · exact mem_union.mpr (.inr p)
  have np := (not_or.mp (mt mem_union.mpr m)).2
  rw [if_neg m,previous,seen_iff]
  by_cases r : i ∈ b.live ∪ g.restart
  · rw [if_pos (mem_union.mpr (.inl r)),if_pos r,inactive,if_neg (Nat.succ_ne_zero t)]
  · have old : i ∉ b.live ∪ pending a t := by
      rw [rest] at r
      exact fun h => r (mem_union.mpr ((mem_union.mp h).imp id (fun m => pend m)))
    have no : i ∉ b.live ∪ g.restart ∪ pending a (t+1) := fun h => (mem_union.mp h).elim r np
    rw [if_neg no,if_neg r,desc.2.2.2.2 i,if_neg old]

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
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable {t : ℕ} {b : Node n j} {coarse : Bool} {a : Schedule n j}

theorem child_member (early : t < j) (hj : j < 44) (g : Transition n) (d : Sample n j)
    (m : d ∈ members k p (compatible k p coarse) t b) (u : Ranks (Fin n))
    (w : witnesses k p d.1 d.2.1 d.2.2.1 d.2.2.2 u a)
    (desc : describes k coarse t b (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a d.2.2.1)
    (rest : g.restart = restart k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a t)
    (live : g.live = retained k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a (t+1))
    (pair : pairMatches a (t+1) g.pair) (mask : d.2.2.2 t = g.eligible)
    (hist : g.history = stateAt coarse k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a (t+1)) :
    d ∈ members k p (compatible k p coarse) (t+1) (child k t b g d) := by
  have hi : t+1 ≤ 44 := by omega
  obtain ⟨paid,cell,_⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨paid,child_within k t b g d cell ?_ mask,
    fun _ => ⟨u,a,w,hist,live,pair,prefix_swap k _ _ hi,?_⟩⟩
  · intro ht
    rw [←w.2.2.1,desc.2.1,rest]
    rfl
  · intro i
    have h := lane_next k early g w.2.2.1 desc (pending_subset w.2.1 t) rest live pair i
    simp only [child]
    rw [prefix_swap k (d.2.1 i) (fun r => u.1 r i) hi]
    exact h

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
open CensusDp

theorem action_output {d : Fin j} {act : Action n} {S J : Finset (Fin n)} {m : ℕ}
    (coarse : Bool) (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val (stateAt coarse k x y a d.val).pending m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    act.output j d.val (stateAt coarse k x y a d.val) S.card m
      (act.newCount (counted k x y a (lowerDate j d.val) d.val)) =
      outputAt coarse k x y a d.val := by
  have lo : lowerDate j d.val ≤ d.val := by unfold lowerDate; split <;> omega
  have pe : (stateAt coarse k x y a d.val).pending = true ↔ (pending a d.val).Nonempty := by
    change decide (1 < (restart k x y a d.val).card) = true ↔ _
    rw [decide_eq_true_eq,pending_size plan]
  have count : resetCount j d.val (stateAt coarse k x y a d.val) =
      (counted k x y a (lowerDate j d.val) d.val).card :=
    register_count coarse d.val _ _ _ plan
  have flags : stepFlags (startDate j) (CensusDp.base j) d.val
      (stateAt coarse k x y a d.val).live (stateAt coarse k x y a d.val).flags
      (act.hasExtra (stateAt coarse k x y a d.val).pending) act.active =
      (stateAt coarse k x y a (d.val+1)).flags := action_flags plan h pe
  unfold Action.output out outputAt
  dsimp only
  rw [←resolved_size plan h res survive,action_pending plan h,count,←output_count plan h lo,
    state_count,flags,resolved_code plan h res survive]
  rfl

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

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
