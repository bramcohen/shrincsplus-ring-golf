import Uniform2754ChainLateProofDpPlanOffer
import Uniform2754ChainLateProofDpPrior
import Uniform2754ChainLateProofDpSlicePlan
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
