import Uniform2754ChainLateProofLateExtra
import Uniform2754ChainLateProofTraceCenter
import Uniform2754ChainLateProofDpNext

/-! A departed mask cannot become live again during its own block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
variable {i : Fin n} {t : ℕ}
open CensusDp

theorem restart_gap (plan : admissibleStops k x y a r) {i : Fin n} {u t : ℕ}
    (hit : reached k x (y i) a i u) (pos : 0 < u) (lo : u ≤ t)
    (mem : i ∈ restart k x y a t) : u + 8 ≤ t := by
  by_cases same : together k x (y i) u
  · have h : i ∈ retained k x y a u := mem_filter.mpr ⟨mem_univ _,hit,same⟩
    have lt : u < t := lt_of_le_of_ne lo (fun e => (mem_filter.mp mem).2.2 (e ▸ h))
    have next := next_iff.mpr (mem_union.mpr (.inl h) :
      i ∈ retained k x y a u ∪ restart k x y a u)
    have later := restart_gap plan next (by omega) lt mem
    omega
  obtain ⟨d,l,h,f⟩ := reachedFace plan hit pos same
  have ne : d ≠ 0 := fun e => same ((faceCenter l h f).mpr e)
  have far := loggedDistance plan (mem_filter.mp mem).2.1
  rw [Nat.add_sub_cancel] at far
  have nz := Int.natAbs_pos.mpr ne
  have req := ageRequired lo nz (faceOffset l h f) far
  have age := (agePrice (.inr (.inr rfl) : rangeCase 1023) nz (by omega) req).1.1
  omega
termination_by t-u
decreasing_by omega

variable {A : ℕ → Finset (Fin n)}

theorem tracked_away (plan : admissibleStops k x y a r) (t : ℕ)
    (valid : ∀ u < t, ∀ i ∈ A u, reached k x (y i) a i (u+1)) :
    Disjoint (tracked A (t/4) t) (restart k x y a t) := by
  apply disjoint_left.mpr
  intro i hi m
  obtain ⟨u,lt,same,h⟩ := (tracked_iff _ _ _ _).mp hi
  have gap := restart_gap plan (valid u lt i h) (by omega) lt m
  omega

theorem tracked_survivors (plan : admissibleStops k x y a r) (t : ℕ)
    (valid : ∀ u < t, ∀ i ∈ A u, reached k x (y i) a i (u+1)) :
    let M := tracked A (t/4) t
    let C := retained k x y a t
    let V := retained k x y a (t+1)
    M ∩ (C ∩ V) = M ∩ V := by
  ext i
  simp only [mem_inter]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  have seen := next_iff.mp (mem_filter.mp h.2).2.1
  exact (mem_union.mp seen).resolve_right (disjoint_left.mp (tracked_away plan t valid) h.1)

#print axioms restart_gap
#print axioms tracked_survivors
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
