import Uniform2754ChainLateProofDpPrevious
import Uniform2754ChainLateProofDpGap

/-! The last recorded visit before a restart is a genuine release. -/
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

theorem previous_release (eq : encode k x y a = z) (hi : t ≤ j)
    (mem : i ∈ restart k x y a t) :
    reached k x (y i) a i (previous z i t) ∧ ¬together k x (y i) (previous z i t) := by
  obtain ⟨le,hit,top⟩ := previous_spec z i t
  have reach : reached k x (y i) a i (previous z i t) := by
    have e := seen_encode k x y a i (previous z i t) (by omega)
    rw [eq] at e
    exact e.mp hit
  refine ⟨reach,?_⟩
  intro same
  have m : i ∈ retained k x y a (previous z i t) := mem_filter.mpr ⟨mem_univ _,reach,same⟩
  by_cases last : previous z i t = t
  · rw [last] at m
    exact (mem_filter.mp mem).2.2 m
  have next := seen_encode k x y a i (previous z i t+1) (by omega)
  rw [eq] at next
  have le' := top _ (by omega : previous z i t+1 ≤ t)
    (next.mpr (next_iff.mpr (mem_union.mpr (.inl m))))
  omega

theorem previous_offset (plan : admissibleStops k x y a r)
    (eq : encode k x y a = z) (hi : t ≤ j) (mem : i ∈ restart k x y a t)
    (pos : 0 < previous z i t) :
    let u := previous z i t
    u+8 ≤ t ∧ ∃ m, 0 < m ∧ m ≤ 4 ∧
      offsetAt (Event.path k x) (Event.path k (y i)) u m ∧
      rawFactor k x (y i) j u = (releaseFee m : ℚ) := by
  obtain ⟨hit,off⟩ := previous_release eq hi mem
  obtain ⟨d,lo,up,h⟩ := reachedFace plan hit pos off
  have ne : d ≠ 0 := fun e => off ((faceCenter lo up h).mpr e)
  exact ⟨restart_gap plan hit pos (previous_spec z i t).1 mem,
    d.natAbs,Int.natAbs_pos.mpr ne,by omega,faceOffset lo up h,faceFee pos lo up h⟩

#print axioms previous_release
#print axioms previous_offset
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
