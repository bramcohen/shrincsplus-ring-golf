import Uniform2754ChainLateProofDpSlice
import Uniform2754ChainLateProofDpCrowdStay
import Uniform2754ChainLateProofDpAge
import Uniform2754ChainLateProofDpGap
import Uniform2754ChainLateProofDpRegisters
import Uniform2754ChainLateProofDpOffer
import Uniform2754ChainLateProofDpResolution
import Uniform2754ChainLateProofDpPrior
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

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
