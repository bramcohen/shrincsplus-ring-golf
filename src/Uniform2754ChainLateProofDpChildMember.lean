import Uniform2754ChainLateProofDpLaneNext
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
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

#print axioms child_member
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
