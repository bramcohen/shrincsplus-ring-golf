import Uniform2754ChainLateProofDpCrowdStay
import Uniform2754ChainLateProofDpWeightPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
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
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

theorem ordered_set (q : Bool → Fin n) (a : Bool) : pairSet (some q) = {q a,q (!a)} := by
  ext i
  simp only [pairSet,mem_filter,mem_univ,true_and,Option.some.injEq,exists_eq_left,
    mem_insert,mem_singleton]
  cases a <;> simp [Bool.exists_bool,eq_comm,or_comm]

variable (coarse : Bool) (b : Node n j)

theorem crowd_single (no : b.pair = none) (d : Sample n j) (hd : d ∈ crowd k p coarse b) :
    dayWeight k d.1 d.2.1 d.2.2.1 j * carryAt k j b d ≤ 1 := by
  rw [carryAt,if_pos le_rfl]
  apply weight_empty (Fin.last j) (crowd_center k p coarse b d hd)
  rw [(last_entries k p coarse b d hd).1,no]
  simp [pairSet]

theorem crowd_pair (hj : j < 44) (x : Ticket) (target : b.cell.target = pathPrefix k x j)
    (q : Bool → Fin n) (somePair : b.pair = some q) (t : ℕ) (et : t+1 = j)
    (d : Sample n j) (hd : d ∈ crowd k p coarse b) :
    let a := Event.turn x t
    dayWeight k d.1 d.2.1 d.2.2.1 j * carryAt k j b d ≤
      paidPair a (rebated j (CensusDp.base j) j b.history.flags) (Event.turn d.1 j)
        (Event.turn (d.2.1 (q a)) j) (Event.turn (d.2.1 (q (!a))) j) := by
  obtain ⟨u,A,h,desc⟩ := (mem_filter.mp hd).2.2 le_rfl
  obtain ⟨s,hs,pair⟩ := (desc.2.2.1 q).mp somePair
  have prev : Event.turn d.1 s.val = Event.turn x t := by
    have same := previous_turn k p coarse b hj et x target d hd u.2
    rw [swap_turn k _ _ _ (by omega)] at same
    rwa [show s.val = t by omega]
  have ne := (pairRestart h.2.1 s pair).1
  dsimp only
  rw [carryAt,if_pos le_rfl,←crowd_rebate k p coarse b hj d hd]
  refine weight_pair (Fin.last j) (crowd_center k p coarse b d hd) q (Event.turn x t) ?_ ?_ ?_ (pairSet b.pair)
  · cases Event.turn x t
    · exact ne
    · exact ne.symm
  · rw [(last_entries k p coarse b d hd).1,somePair]
    exact ordered_set _ _
  · intro v
    have f := pair_fees (x:=d.1) (y:=d.2.1) hj u A h.2.1 s q pair v
    rw [prev,show s.val+2 = j+1 by omega,hs] at f
    exact f

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
