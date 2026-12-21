import Uniform2754ChainLateProofDpOrigin
import Uniform2754ChainLateProofTraceCounted

/-! A counted activation must meet the age cutoff in its pool. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {p : Profile} {x : Ticket} {y : Bucket n} {z : Trace n j}
variable {a : Schedule n j} {r : Fin n → ℕ} {i : Fin n} {t : ℕ}

theorem previous_after {l : ℕ} :
    l < previous z i t ↔ i ∈ historySet z l t := by
  obtain ⟨le,hit,top⟩ := previous_spec z i t
  rw [historySet,mem_filter]
  constructor
  · intro lt
    cases e : previous z i t with
    | zero => omega
    | succ u =>
      rw [e,seen] at hit
      obtain ⟨h,m⟩ := hit
      exact ⟨mem_univ _,⟨u,h⟩,by simp;omega,by simp;omega,m⟩
  · rintro ⟨_,d,lo,hi,m⟩
    have h : seen z i (d.val+1) := by rw [seen]; exact ⟨d.isLt,m⟩
    have bound := top _ hi h
    omega

theorem reset_age (plan : admissibleStops k x y a r) {l : ℕ}
    (hit : i ∈ historySet (encode k x y a) l t)
    (mem : i ∈ restart k x y a t) : l+9 ≤ t := by
  obtain ⟨d,lo,hi,m⟩ := (mem_filter.mp hit).2
  have reachedAt := next_iff.mpr (show i ∈ retained k x y a d.val ∪ restart k x y a d.val from m)
  have gap := restart_gap plan reachedAt (by omega) hi mem
  omega

theorem direct_age (plan : admissibleStops k x y a r) {l : ℕ}
    (hit : i ∈ counted k x y a l t) (mem : i ∈ fresh k x y a t) : 9 ≤ t-l := by
  obtain ⟨m,no⟩ := mem_sdiff.mp mem
  have off := (mem_filter.mp m).2.2
  have hist := (mem_union.mp ((mem_union.mp hit).resolve_right no)).resolve_right off
  have le := reset_age plan hist m
  omega

theorem pair_age (plan : admissibleStops k x y a r) {l : ℕ} (lo : l ≤ t)
    (hi : t ≤ j) (hit : i ∈ counted k x y a l t)
    (mem : i ∈ restart k x y a (t+1)) (sub : pending a t ⊆ restart k x y a t) :
    8 ≤ t-l := by
  have hist : i ∈ historySet (encode k x y a) l (t+1) := by
    rw [history_step _ _ (⟨t,by omega⟩ : Fin (j+1)) lo]
    rcases mem_union.mp hit with seen | prev
    · rcases mem_union.mp seen with early | live
      · exact mem_union.mpr (.inl early)
      · exact mem_union.mpr (.inr (mem_union.mpr (.inl live)))
    · exact mem_union.mpr (.inr (mem_union.mpr (.inr (sub prev))))
  have le := reset_age plan hist mem
  omega

theorem unused_first (no : i ∉ counted k x y a 0 t) :
    previous (encode k x y a) i t = 0 := by
  apply Nat.eq_zero_of_not_pos
  exact fun h => no (mem_union.mpr (.inl (mem_union.mpr (.inl (previous_after.mp h)))))

#print axioms direct_age
#print axioms pair_age
#print axioms unused_first
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
