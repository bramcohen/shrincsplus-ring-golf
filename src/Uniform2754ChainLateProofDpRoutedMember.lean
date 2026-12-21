import Uniform2754ChainLateProofDpRouted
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

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j) (s : TurnSlice n)
    (act : Action n)

theorem routed_member (hj : j < 44) {rebate : Bool} (yes : coherent e.val b s k rebate)
    (d : Sample n j) (mem : d ∈ members k p (compatible k p coarse) e.val b)
    (accept : s.accepts e.val b d) (pick : takesAt k p coarse e b act d)
    (price : List ℕ → List ℕ → ℕ → Bool → ℚ) (hp : Prices j d.2.2.2 price)
    (cont : Hist → ℚ) :
    let g := routed coarse e b s act
    d ∈ members k p (compatible k p coarse) (e.val+1) (child k e.val b g d) ∧
    evaluateSet j e.val coarse price cont b.history b.cell.mask b.live s.survivors
      (routedOutput e b s act) = closeCost j d.2.2.2 e.val * cont g.history := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  have cell := (mem_filter.mp mem).2.1
  have ht := lt_trans e.isLt hj
  have shape := shape_of_plan k w.2.1 desc
  have res := slice_resolution ht u w.2.1 shape.pend desc.2.2.1 accept (yes.2 d cell accept).2
  have surv := slice_survive ht u desc.2.1 accept
  have past : ∀ l < e.val, b.cell.mask l =
      eligibility k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a l := by
    rw [w.2.2.2]
    exact fun l h => (cell.2.2 l h).symm
  obtain ⟨rest,live,pair,mask,outEq,hist⟩ :=
    route_facts k coarse e b s act w.2.1 desc w.2.2.1 cell.2.1 past route res surv
  refine ⟨child_member k p e.isLt hj _ d mem u w desc rest live pair ?_ hist,?_⟩
  · rw [mask,w.2.2.2]
  · rw [←w.2.2.2] at hp
    rw [prefix_evaluate past,outEq,hist,surv,desc.2.1,desc.1,←w.2.2.2]
    exact evaluate_schedule w.2.1 e.isLt coarse hp cont

#print axioms routed_member
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
