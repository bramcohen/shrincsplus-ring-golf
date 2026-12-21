import Uniform2754ChainLateProofDpChild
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

#print axioms prefix_swap
#print axioms lane_next
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
