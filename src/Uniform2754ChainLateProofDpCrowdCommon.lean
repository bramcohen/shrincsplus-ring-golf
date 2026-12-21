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
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (coarse : Bool) (b : Node n j)

theorem crowd_masks (d e : Sample n j) (hd : d ∈ crowd k p coarse b)
    (he : e ∈ crowd k p coarse b) : d.2.2.2 = e.2.2.2 := by
  funext t
  rcases lt_trichotomy t j with h|rfl|h
  · exact ((mem_filter.mp hd).2.1.2.2 t h).trans ((mem_filter.mp he).2.1.2.2 t h).symm
  · exact (last_entries k p coarse b d hd).2.trans (last_entries k p coarse b e he).2.symm
  · exact (paid_off k p (d:=d) (mem_filter.mp hd).1 t h).trans
      (paid_off k p (d:=e) (mem_filter.mp he).1 t h).symm

theorem crowd_center (d : Sample n j) (hd : d ∈ crowd k p coarse b) :
    ∀ i ∈ (d.2.2.1 (Fin.last j)).1, together k d.1 (d.2.1 i) j := by
  obtain ⟨u,a,h,desc⟩ := (mem_filter.mp hd).2.2 le_rfl
  intro i hi
  have live : i ∈ b.live := by rw [(last_entries k p coarse b d hd).1] at hi; exact hi
  have sub := (mem_filter.mp hd).2.1.1
  have helper := sub.2 i
  have target := sub.1
  rw [desc.2.2.2.2 i,if_pos (mem_union.mpr (.inl live))] at helper
  rw [desc.2.2.2.1] at target
  rw [desc.2.1] at live
  have same := (mem_filter.mp live).2.2
  unfold together at same ⊢
  exact (helper j le_rfl).trans (same.trans (target j le_rfl).symm)

theorem crowd_rebate (hj : j < 44) (d : Sample n j) (hd : d ∈ crowd k p coarse b) :
    rebated j (CensusDp.base j) j (flagsAt k d.1 d.2.1 d.2.2.1 j) =
      rebated j (CensusDp.base j) j b.history.flags := by
  obtain ⟨u,a,h,desc⟩ := (mem_filter.mp hd).2.2 le_rfl
  have eq := funext (day_swap (k:=k) (x:=d.1) (y:=d.2.1) (z:=d.2.2.1) hj u)
  have flags : b.history.flags = flagsAt k d.1 d.2.1 d.2.2.1 j := by
    rw [desc.1]
    change flagsAt k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) (encode k _ _ a) j = _
    rw [h.2.2.1,flagsAt,eq]
    rfl
  rw [flags]

#print axioms crowd_masks
#print axioms crowd_center
#print axioms crowd_rebate
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
