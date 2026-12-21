import Uniform2754ChainLateProofDpCrowd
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

theorem consecutive_turn (x y : Ticket) (t : ℕ) (same : together k x y t)
    (next : together k x y (t+1)) : Event.turn y t = Event.turn x t := by
  unfold together at same next
  rw [Path.follows,Path.follows,same] at next
  exact stepChoice next

theorem swap_turn (x : Ticket) (u : Vector11) (t : ℕ) (ht : t < 44) :
    Event.turn (rerank k x u) t = Event.turn x t := swapDir k x u t ht

variable (coarse : Bool) (b : Node n j)

theorem crowd_stay (hj : j < 44) (d : Sample n j) (hd : d ∈ crowd k p coarse b)
    (i : Fin n) (hi : i ∈ b.live) :
    Event.turn (d.2.1 i) j = Event.turn d.1 j := by
  obtain ⟨u,a,h,desc⟩ := (mem_filter.mp hd).2.2 le_rfl
  rw [desc.2.1] at hi
  have next := (finalCenter h.2.1 hi).1
  have eq := consecutive_turn k _ _ j (mem_filter.mp hi).2.2 (mem_filter.mp next).2.2
  simpa only [rerankBucket,swap_turn k _ _ j hj] using eq

theorem previous_turn {t : ℕ} (hj : j < 44) (ht : t+1 = j) (x : Ticket)
    (target : b.cell.target = pathPrefix k x j) (d : Sample n j) (hd : d ∈ crowd k p coarse b)
    (u : Vector11) : Event.turn (rerank k d.1 u) t = Event.turn x t := by
  have m := (mem_filter.mp hd).2.1.1.1
  rw [target] at m
  rw [swap_turn k _ _ t (by omega)]
  exact consecutive_turn k x d.1 t (m _ (by omega)) (m _ (by omega))

#print axioms crowd_stay
#print axioms previous_turn
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
