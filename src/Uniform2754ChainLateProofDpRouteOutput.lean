import Uniform2754ChainLateProofDpRouteSets
import Uniform2754ChainLateProofDpValid
import Uniform2754ChainLateProofDpDirectResult
import Uniform2754ChainLateProofDpResolution
import Uniform2754ChainLateProofDpChoices
import Uniform2754ChainLateProofDpPools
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

def Action.mask (C V : Finset (Fin n)) (serves : Bool) : Action n → Finset (Fin n)
  | .idle => if ¬serves ∧ C ⊆ V then smallGroup C else ∅
  | .single i _ hit => if hit then ∅ else {i}
  | .duo _ => ∅

theorem takes_mask {d : Fin j} {act : Action n} (h : takes k x y a d act)
    {serves : Bool} (service : serves = true ↔ grant k x a d.val) :
    act.mask (retained k x y a d.val) (retained k x y a (d.val+1)) serves =
      eligibility k x y a d.val := by
  rw [eligibility,dif_pos d.isLt]
  cases act with
  | idle =>
    obtain ⟨empty,none⟩ := h
    simp only [Action.mask,needCenter,service,empty,none,not_false_eq_true,true_and,
      filter_empty]
  | single i center hit =>
    obtain ⟨freshEq,m,_⟩ := h
    cases hit <;> simp [Action.mask,needCenter,freshEq,m]
    ext l
    simp [eq_comm]
  | duo q =>
    obtain ⟨empty,m⟩ := h
    simp [Action.mask,needCenter,empty,m]

theorem idle_code (C V : Finset (Fin n)) (s : Bool) :
    testCode C V (Action.idle.mask C V s) =
      if !s && (C ∩ V).card = C.card && 0 < C.card && C.card ≤ 3 then 2 else 3 := by
  have iff : (C ∩ V).card = C.card ↔ C ⊆ V := by
    rw [←inter_eq_left]
    exact ⟨fun e => eq_of_subset_of_card_le inter_subset_left e.ge, fun e => by rw [e]⟩
  simp only [Action.mask,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true,iff]
  cases s <;> by_cases sub : C ⊆ V <;>
    simp only [Bool.false_eq_true,not_false_eq_true,not_true_eq_false,true_and,false_and,
      sub,and_false,if_false,if_true,group_code,Bool.and_eq_true,decide_eq_true_eq] <;>
    simp [testCode]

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

def Action.joiners : Action n → Finset (Fin n)
  | .single i center hit => if center ∧ ¬hit then {i} else ∅
  | _ => ∅

variable {d : Fin j} {act : Action n}

theorem takes_joiners (plan : admissibleStops k x y a r) (h : takes k x y a d act) :
    act.newLanes ∩ retained k x y a (d.val+1) = act.joiners := by
  cases act with
  | idle => simp [Action.newLanes,Action.joiners]
  | duo q => simp [Action.newLanes,Action.joiners]
  | single i center hit =>
    obtain ⟨eq,m,same⟩ := h
    have obs := plan.1 d
    rw [m,positiveAt] at obs
    have yes : i ∈ fresh k x y a d.val := by simp [eq]
    have reach := next_iff.mpr (mem_union.mpr (.inr (mem_sdiff.mp yes).1) :
      i ∈ retained k x y a d.val ∪ restart k x y a d.val)
    have on : i ∈ retained k x y a (d.val+1) ↔ center = true ∧ hit = false := by
      rw [retained,mem_filter,and_iff_right (mem_univ _),and_iff_right reach]
      exact (direct_result j obs.1 center same).1
    ext l
    simp only [Action.newLanes,Action.joiners,mem_inter,mem_singleton]
    by_cases e : l = i
    · subst l
      rw [on]
      cases hit <;> cases center <;> simp
    · split <;> simp [e]

theorem takes_live (plan : admissibleStops k x y a r) (h : takes k x y a d act) :
    let V := retained k x y a (d.val+1)
    V = (retained k x y a d.val ∩ V) ∪ (pending a d.val ∩ V) ∪ act.joiners := by
  dsimp only
  rw [←takes_joiners plan h]
  ext i
  simp only [mem_inter,mem_union]
  have sub : i ∈ retained k x y a (d.val+1) →
      i ∈ retained k x y a d.val ∨ i ∈ act.newLanes ∨ i ∈ pending a d.val := by
    intro m
    have e := next_iff.mp (mem_filter.mp m).2.1
    rwa [takes_restart plan h,mem_union,mem_union] at e
  constructor
  · intro m
    rcases sub m with old|one|pair
    · exact .inl (.inl ⟨old,m⟩)
    · exact .inr ⟨one,m⟩
    · exact .inl (.inr ⟨pair,m⟩)
  · rintro ((h|h)|h) <;> exact h.2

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

def Action.nextLive (S J : Finset (Fin n)) (act : Action n) :=
  S ∪ J ∪ act.joiners

def Action.extraLive : Action n → ℕ
  | .single _ center hit => if center ∧ ¬hit then 1 else 0
  | _ => 0

theorem Action.joiners_card (act : Action n) : act.joiners.card = act.extraLive := by
  cases act with
  | single i c h => cases c <;> cases h <;> simp [joiners,extraLive]
  | _ => simp [joiners,extraLive]

variable {d : Fin j} {act : Action n} {pend : Bool} {m : ℕ} {S J : Finset (Fin n)}

theorem resolved_live (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val pend m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    act.nextLive S J = retained k x y a (d.val+1) := by
  rw [Action.nextLive,survive,←res.joins]
  exact (takes_live plan h).symm

theorem resolved_size (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val pend m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    (retained k x y a (d.val+1)).card = joined S.card m + act.extraLive := by
  have old : Disjoint S J := by
    rw [survive,←res.joins]
    exact disjoint_left.mpr fun i mi mj =>
      (mem_filter.mp (pending_subset plan _ (mem_inter.mp mj).1)).2.2 (mem_inter.mp mi).1
  have new : Disjoint (S ∪ J) act.joiners := by
    rw [survive,←res.joins,←takes_joiners plan h,←takes_fresh h]
    apply disjoint_left.mpr
    intro i hit jo
    obtain ⟨started,off⟩ := mem_sdiff.mp (mem_inter.mp jo).1
    rcases mem_union.mp hit with l|p
    · exact (mem_filter.mp started).2.2 (mem_inter.mp l).1
    · exact off (mem_inter.mp p).1
  rw [←resolved_live plan h res survive,Action.nextLive,card_union_of_disjoint new,
    card_union_of_disjoint old,res.size,Action.joiners_card,joined]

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

def Action.code (live i : ℕ) (serves : Bool) : Action n → ℕ
  | .idle => if !serves && i = live && 0 < live && live ≤ 3 then 2 else 3
  | .single _ center hit => if hit then 3 else if center then 1 else 0
  | .duo _ => 3

theorem single_code (C V : Finset (Fin n)) (i : Fin n) (s c u : Bool)
    (off : i ∉ C) (join : ({i} : Finset _) ∩ V = (Action.single i c u).joiners) :
    testCode C V ((Action.single i c u).mask C V s) = (Action.single i c u).code C.card (C ∩ V).card s := by
  have mem : i ∈ V ↔ i ∈ (Action.single i c u).joiners := by rw [←join]; simp
  cases u
  · cases c
    · have no : i ∉ V := by simpa [Action.joiners] using mem
      simp [Action.mask,Action.code,testCode,off,no]
    · have yes : i ∈ V := by simpa [Action.joiners] using mem
      simp [Action.mask,Action.code,testCode,off,yes]
  · simp [Action.mask,Action.code,testCode]

theorem resolved_code {d : Fin j} {act : Action n} {pend : Bool} {m : ℕ} {S J : Finset (Fin n)}
    (plan : admissibleStops k x y a r) (h : takes k x y a d act)
    (res : Resolution k x y a d.val pend m J)
    (survive : S = retained k x y a d.val ∩ retained k x y a (d.val+1)) :
    testCode (retained k x y a d.val) (retained k x y a (d.val+1)) (eligibility k x y a d.val) =
      act.code (retained k x y a d.val).card S.card (pend && m = 0) := by
  rw [←takes_mask h res.serves,survive]
  cases act with
  | idle => exact idle_code _ _ _
  | duo q => simp [Action.mask,testCode,Action.code]
  | single i c u =>
    apply single_code
    · have hi : i ∈ fresh k x y a d.val := by rw [h.1]; exact mem_singleton_self _
      exact (mem_filter.mp (mem_sdiff.mp hi).1).2.2
    · exact takes_joiners plan h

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

def addition (C : Finset (Fin n)) (i : Fin n) : ℕ := if i ∈ C then 0 else 1

variable (C O : Finset (Fin n)) (i q : Fin n)

theorem addition_range : addition C i ∈ range 2 := by
  unfold addition
  split <;> decide

theorem addition_mem (off : i ∉ O) : i ∈ poolSet C O (addition C i) := by
  by_cases m : i ∈ C <;> simp [addition,poolSet,m,off]

theorem addition_card : (C ∪ {i}).card = C.card + addition C i := by
  rw [union_comm,singleton_union]
  by_cases m : i ∈ C
  · simp [addition,m,insert_eq_of_mem m]
  · rw [card_insert_of_notMem m,addition,if_neg m]

theorem addition_pair (ne : i ≠ q) :
    (C ∪ {i,q}).card = C.card + (addition C i + addition C q) := by
  have e : C ∪ {i,q} = (C ∪ {i}) ∪ {q} := by
    ext l
    simp [or_assoc]
  rw [e,addition_card,addition_card,add_assoc]
  simp [addition,ne.symm]

theorem addition_space (ne : i ≠ q) (oi : i ∉ O) (oq : q ∉ O) :
    (if addition C i = addition C q then 1 else 0) < (poolSet C O (addition C q)).card := by
  have mi := addition_mem C O i oi
  have mq := addition_mem C O q oq
  split
  next e =>
    rw [e] at mi
    exact one_lt_card.mpr ⟨i,mi,q,mq,ne⟩
  next => exact card_pos.mpr ⟨q,mq⟩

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

def Action.newCount (C : Finset (Fin n)) : Action n → ℕ
  | .idle => 0
  | .single i _ _ => addition C i
  | .duo q => addition C (q false) + addition C (q true)

def Action.hasExtra (pending : Bool) : Action n → Bool
  | .single _ center hit => pending || !(center || hit)
  | _ => pending

def Action.active : Action n → Bool
  | .idle => false
  | _ => true

def Action.output (j t : ℕ) (h : Hist) (i m added : ℕ) (act : Action n) :=
  out j t h (joined i m + act.extraLive) added act.nextPair.isSome
    (act.hasExtra h.pending) act.active (act.code h.live i (h.pending && m = 0))

theorem Action.count_card (C : Finset (Fin n)) (act : Action n)
    (ne : ∀ q, act = .duo q → q false ≠ q true) :
    (C ∪ act.started).card = C.card + act.newCount C := by
  have empty : pairSet (n:=n) none = ∅ := by simp [pairSet]
  cases act with
  | idle => simp [started,newLanes,nextPair,empty,newCount]
  | single i c u => simpa [started,newLanes,nextPair,empty,newCount] using addition_card C i
  | duo q =>
    have eq : pairSet (some q) = {q false,q true} := by
      ext i
      simp [pairSet,Bool.exists_bool,eq_comm]
    simpa [started,newLanes,nextPair,eq,newCount] using addition_pair C _ _ (ne q rfl)

theorem output_count {d : Fin j} {act : Action n} (plan : admissibleStops k x y a r)
    (h : takes k x y a d act) {l : ℕ} (lo : l ≤ d.val) :
    (counted k x y a l (d.val+1)).card =
      (counted k x y a l d.val).card + act.newCount (counted k x y a l d.val) := by
  rw [takes_count plan h lo]
  apply Action.count_card
  rintro q rfl
  exact (pairRestart plan d h.2).1

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
