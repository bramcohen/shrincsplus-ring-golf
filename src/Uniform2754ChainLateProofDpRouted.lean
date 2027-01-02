import Uniform2754ChainLateProofDpOffer
import Uniform2754ChainLateProofDpAge
import Uniform2754ChainLateProofDpGap
import Uniform2754ChainLateProofDpRegisters
import Uniform2754ChainLateProofDpResolution
import Uniform2754ChainLateProofDpPrior
import Uniform2754ChainLateProofDpSlice
import Uniform2754ChainLateProofDpCrowdStay
import Uniform2754ChainLateProofDpRouteOutput
import Uniform2754ChainLateProofDpAdmission
import Uniform2754ChainLateProofDpRestart
import Uniform2754ChainLateProofTraceSplit
import Uniform2754ChainLateProofDpWeightPair
import Uniform2754ChainLateProofDpOutput
import Uniform2754ChainLateProofDpChildMember
import Uniform2754ChainLateProofDpNextHistory
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
section
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable {t : ℕ} {b : Node n j} {s : TurnSlice n} {d : Sample n j}

theorem slice_survive (ht : t < 44) (u : Ranks (Fin n))
    (live : b.live = retained k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a t)
    (accept : s.accepts t b d) :
    s.survivors = b.live ∩ retained k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a (t+1) := by
  rw [←accept.1,surviveSet,live]
  ext i
  rw [mem_filter,mem_inter]
  apply and_congr_right
  intro m
  have same := (mem_filter.mp m).2.2
  rw [←swap_turn k d.1 u.2 t ht,←swap_turn k (d.2.1 i) (fun l => u.1 l i) t ht]
  constructor
  · intro h
    refine mem_filter.mpr ⟨mem_univ _,next_iff.mpr (mem_union.mpr (.inl m)),?_⟩
    unfold together at same ⊢
    rw [Path.follows,Path.follows,same]
    change (Event.path k (rerankBucket k d.2.1 u i)).dir t =
      (Event.path k (rerank k d.1 u.2)).dir t at h
    rw [h]
  · exact fun hi => consecutive_turn k _ _ t same (mem_filter.mp hi).2.2

theorem slice_resolution (ht : t < 44) (u : Ranks (Fin n)) {rebate : Bool}
    (plan : admissibleStops k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a r)
    (pend : b.history.pending = b.pair.isSome) (matchPair : pairMatches a t b.pair)
    (accept : s.accepts t b d) (mode : paidMode t b s rebate d) :
    Resolution k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a t
      b.history.pending s.mode s.joinedSet := by
  rw [pend]
  rcases mode with ⟨none,m,J,_⟩ | ⟨q,pair,m,J,_⟩
  · rw [none] at matchPair
    rw [none,m,J]
    exact no_resolution matchPair
  · obtain ⟨e,eq,p⟩ := (matchPair q).mp pair
    subst t
    have h := pair_resolution plan e q p
    rw [pair,m,J]
    simpa only [rerankBucket,swap_turn k _ _ (e.val+1) ht,
      swap_turn k _ _ e.val (by omega),accept.2.1,Option.isSome,Nat.add_sub_cancel] using h

#print axioms slice_resolution
#print axioms slice_survive
end Ranked
end StopCover
end

section
section
section
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
variable {a : Schedule n j} {r : Fin n → ℕ} {i : Fin n} {t : ℕ}

theorem next_unused (plan : admissibleStops k x y a r)
    (m : i ∈ restart k x y a (t+1)) :
    i ∉ retained k x y a t ∪ restart k x y a t := by
  intro h
  have g := restart_gap plan (next_iff.mpr h) (by omega) le_rfl m
  omega

theorem next_previous (plan : admissibleStops k x y a r)
    (m : i ∈ restart k x y a (t+1)) :
    previous (encode k x y a) i (t+1) = previous (encode k x y a) i t := by
  rw [previous,if_neg]
  exact fun h => next_unused plan m (by obtain ⟨_,e⟩ := h; exact e)

theorem next_off (plan : admissibleStops k x y a r)
    (m : i ∈ restart k x y a (t+1)) : i ∉ occupied k x y a t := by
  intro h
  exact next_unused plan m (mem_union.mpr ((mem_union.mp h).imp id
    (fun q => pending_subset plan t q)))

theorem fresh_off (m : i ∈ fresh k x y a t) : i ∉ occupied k x y a t := by
  obtain ⟨hit,out⟩ := mem_sdiff.mp m
  exact fun h => (mem_union.mp h).elim (mem_filter.mp hit).2.2 out

#print axioms next_off
#print axioms next_previous
end Ranked
end StopCover
end

namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

theorem offer_action {d : Fin j} {act : Action n} {S J : Finset (Fin n)} {m : ℕ}
    {D : Type} (T : Action n → D → Prop) (c : Bool) (h : Hist) (e : D)
    (plan : admissibleStops k x y a r) (route : takes k x y a d act)
    (res : Resolution k x y a d.val h.pending m J)
    (live : h.live = (retained k x y a d.val).card)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1))
    (pick : T act e) :
    actionOffered T c d.val h S.card m (counted k x y a (lowerDate j d.val) d.val)
      (occupied k x y a d.val) j e := by
  cases act with
  | idle =>
    refine .inl ⟨?_,pick⟩
    rw [allowIdle,Bool.or_eq_true,res.serves,decide_eq_true_eq,live]
    exact idle_reason plan d route
  | single i center hit =>
    have freshMem : i ∈ fresh k x y a d.val := by rw [route.1]; exact mem_singleton_self _
    exact offer_single T c _ _ _ _ _ _ _ e i center hit (fresh_off freshMem)
      (fun old => direct_age plan old freshMem) pick
  | duo q =>
    have pair : a d = .inr q := route.2
    obtain ⟨ne,mem⟩ := pairRestart plan d pair
    have lo : lowerDate j d.val ≤ d.val := by unfold lowerDate; split <;> omega
    have stay : retained k x y a d.val ⊆ retained k x y a (d.val+1) :=
      fun _ m => (pairCenter plan d pair m).1
    refine offer_duo T c _ _ _ _ _ _ _ e q ?_ ?_ (fun b => next_off plan (mem b).2)
      (fun b old => pair_age plan lo d.isLt.le old (mem b).2 (pending_subset plan _)) pick
    · rw [survive,inter_eq_left.mpr stay,live]
    · cases c; exact ne; exact ne.symm

#print axioms offer_action
end Ranked
end StopCover
end

namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)

def takesAt (act : Action n) (d : Sample n j) :=
  ∃ u a, witnesses k p d.1 d.2.1 d.2.2.1 d.2.2.2 u a ∧
    describes k coarse e.val b (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a d.2.2.1 ∧
    takes k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a e act

theorem slice_offer (hj : j < 44) {s : TurnSlice n} {rebate : Bool}
    (yes : coherent e.val b s k rebate) (d : Sample n j)
    (mem : d ∈ members k p (compatible k p coarse) e.val b) (accept : s.accepts e.val b d) :
    actionOffered (takesAt k p coarse e b) s.turn e.val b.history s.survivors.card s.mode
      (prior b (lowerDate j e.val) e.val) (activeSet b) j d := by
  obtain ⟨cell,valid⟩ := (mem_filter.mp mem).2
  obtain ⟨u,a,w,desc⟩ := valid e.isLt.le
  have ht := lt_trans e.isLt hj
  have shape := shape_of_plan k w.2.1 desc
  have res := slice_resolution ht u w.2.1 shape.pend desc.2.2.1 accept (yes.2 d cell accept).2
  have surv := slice_survive ht u desc.2.1 accept
  rw [desc.2.1] at surv
  obtain ⟨act,route⟩ := takes_some w.2.1 e
  rw [prior_eq k desc w.2.2.1 cell.2.1,activeSet,desc.2.1,pair_set_eq desc.2.2.1]
  exact offer_action _ _ _ _ w.2.1 route res (by rw [shape.live,desc.2.1]) surv
    ⟨u,a,w,desc,route⟩

#print axioms slice_offer
end Ranked
end StopCover
end

section
section
section
section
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

#print axioms flags_step
#print axioms extra_iff
end StopCover
end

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

#print axioms flags_schedule
end StopCover
end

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

#print axioms takes_extra
#print axioms takes_active
end Ranked
end StopCover
end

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

#print axioms action_pending
#print axioms action_flags
end Ranked
end StopCover
end

section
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

#print axioms action_output
end Ranked
end StopCover
end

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
