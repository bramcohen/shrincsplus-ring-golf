import Uniform2754ChainLateProofDpSlice
import Uniform2754ChainLateProofDpCrowdStay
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
