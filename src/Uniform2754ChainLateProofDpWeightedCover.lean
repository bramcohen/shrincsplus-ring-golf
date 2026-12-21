import Uniform2754ChainLateProofDpAssignment
import Mathlib.Data.Finset.Max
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
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)


/-- Samples sharing a child may use different debit factors. Keep the largest
edge weight within each child so the rectangle is charged just once. -/
theorem weighted_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (limit : ℚ) (nl : 0 ≤ limit) (kid : Sample n j → Node n j) (fee : Sample n j → ℚ)
    (hit : ∀ d ∈ U, advances k p ok t b d (kid d,fee d))
    (sub : ∀ d ∈ U, ∀ x y, inside (kid d).cell.target (kid d).cell.lane x y → inside X Y x y)
    (disj : ∀ d ∈ U, ∀ e ∈ U, ∀ x y,
      inside (kid d).cell.target (kid d).cell.lane x y →
      inside (kid e).cell.target (kid e).cell.lane x y → kid d = kid e)
    (cost : ∀ d ∈ U, boxMass X Y * (fee d * V (t+1) (kid d).history) ≤ limit) :
    coversDay k p ok V t b U limit := by
  by_cases empty : U = ∅
  · rw [empty]
    exact Pays.empty nl
  let group := fun c => U.filter (fun d => kid d = c)
  let best := fun c => if h : (group c).Nonempty then
    (exists_max_image (group c) fee h).choose else (nonempty_iff_ne_empty.mpr empty).choose
  have spec (d : Sample n j) (m : d ∈ U) :
      best (kid d) ∈ U ∧ kid (best (kid d)) = kid d ∧ fee d ≤ fee (best (kid d)) := by
    have md : d ∈ group (kid d) := mem_filter.mpr ⟨m,rfl⟩
    have ne : (group (kid d)).Nonempty := ⟨d,md⟩
    simp only [best,dif_pos ne]
    have h := (exists_max_image (group (kid d)) fee ne).choose_spec
    exact ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.1).2,h.2 d md⟩
  obtain ⟨e,me,top⟩ := exists_max_image U (fun d => fee d * V (t+1) (kid d).history)
    (nonempty_iff_ne_empty.mpr empty)
  let edge := fun d => (kid d,fee (best (kid d)))
  have h : coversDay k p ok V t b U (boxMass X Y * (fee e * V (t+1) (kid e).history)) := by
    refine assignment_cover k p ok V t b early nn U X Y _ _ (hit e me).1 (nn _ _) edge ?_ sub ?_ ?_
    · intro d m
      exact ⟨(hit _ (spec d m).1).1,(hit d m).2.1,(hit d m).2.2.trans
        (mul_le_mul_of_nonneg_right (spec d m).2.2 (zero_le_one.trans (carry_one _ _ _ _)))⟩
    · intro d m f mf x y hx hy
      unfold edge
      rw [disj d m f mf x y hx hy]
    · intro d m
      have le := top _ (spec d m).1
      rw [(spec d m).2.1] at le
      exact le
  exact Pays.mono h Subset.rfl (cost e me)

#print axioms weighted_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
