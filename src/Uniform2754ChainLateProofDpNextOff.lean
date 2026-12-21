import Uniform2754ChainLateProofDpAge
import Uniform2754ChainLateProofDpGap
import Uniform2754ChainLateProofDpRegisters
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

theorem next_unused (plan : admissibleStops k x y a r)
    (m : i ∈ restart k x y a (t+1)) :
    i ∉ retained k x y a t ∪ restart k x y a t := by
  intro h
  have g := restart_gap plan (next_iff.mpr h) (by omega) le_rfl m
  omega

theorem next_previous (plan : admissibleStops k x y a r)
    (m : i ∈ restart k x y a (t+1)) :
    previous (encode k x y a) i (t+1) = previous (encode k x y a) i t := by
  rw [previous,if_neg]
  exact fun h => next_unused plan m (by obtain ⟨_,e⟩ := h; exact e)

theorem next_off (plan : admissibleStops k x y a r)
    (m : i ∈ restart k x y a (t+1)) : i ∉ occupied k x y a t := by
  intro h
  exact next_unused plan m (mem_union.mpr ((mem_union.mp h).imp id
    (fun q => pending_subset plan t q)))

theorem fresh_off (m : i ∈ fresh k x y a t) : i ∉ occupied k x y a t := by
  obtain ⟨hit,out⟩ := mem_sdiff.mp m
  exact fun h => (mem_union.mp h).elim (mem_filter.mp hit).2.2 out

#print axioms next_off
#print axioms next_previous
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
