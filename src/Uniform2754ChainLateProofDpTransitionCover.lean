import Uniform2754ChainLateProofDpDayCover
import Mathlib.Data.Finset.Max
import Uniform2754ChainLateProofDpStable
import Uniform2754ChainLateProofDpWeight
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
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

theorem box_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (w v : ℚ) (nw : 0 ≤ w) (nv : 0 ≤ v)
    (B : Finset (Node n j × ℚ))
    (hit : ∀ d ∈ U, ∃ e ∈ B, advances k p ok t b d e)
    (positive : ∀ e ∈ B, 0 ≤ e.2)
    (sub : ∀ e ∈ B, ∀ x y, inside e.1.cell.target e.1.cell.lane x y → inside X Y x y)
    (disj : ∀ x y, ∀ e ∈ B, inside e.1.cell.target e.1.cell.lane x y →
      ∀ f ∈ B, inside f.1.cell.target f.1.cell.lane x y → e = f)
    (cost : ∀ e ∈ B, e.2 * V (t+1) e.1.history ≤ w * v) :
    coversDay k p ok V t b U (boxMass X Y * (w * v)) := by
  refine ⟨B,fun e he => mul_nonneg (positive e he) (capacity_nn V _ _ nn),hit,?_⟩
  let value := fun e : Node n j × ℚ => e.2 * V (t+1) e.1.history
  have eq (e : Node n j × ℚ) : bill V t e =
      boxMass e.1.cell.target e.1.cell.lane * value e := by
    rw [bill,capacity,if_pos (show t+1 ≤ j from early)]
    unfold value
    ring
  simp_rw [eq]
  rw [←box_average X Y]
  refine disjoint_boxes B _ _ value _ ?nn disj ?cost
  case cost =>
    intro x y e he xy
    rw [if_pos (sub e he x y xy)]
    exact cost e he
  case nn =>
    intro x y
    split
    · exact mul_nonneg nw nv
    · exact le_rfl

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
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

theorem assignment_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (w v : ℚ) (nw : 0 ≤ w) (nv : 0 ≤ v) (kid : Sample n j → Node n j × ℚ)
    (hit : ∀ d ∈ U, advances k p ok t b d (kid d))
    (sub : ∀ d ∈ U, ∀ x y, inside (kid d).1.cell.target (kid d).1.cell.lane x y → inside X Y x y)
    (disj : ∀ d ∈ U, ∀ e ∈ U, ∀ x y,
      inside (kid d).1.cell.target (kid d).1.cell.lane x y →
      inside (kid e).1.cell.target (kid e).1.cell.lane x y → kid d = kid e)
    (cost : ∀ d ∈ U, (kid d).2 * V (t+1) (kid d).1.history ≤ w * v) :
    coversDay k p ok V t b U (boxMass X Y * (w * v)) := by
  let : DecidableEq (Node n j × ℚ) := Classical.typeDecidableEq _
  refine box_cover k p ok V t b early nn U X Y w v nw nv (U.image kid)
    (fun d m => ⟨_,mem_image_of_mem kid m,hit d m⟩) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact (hit d m).1
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact sub d m
  · intro x y c hc h f hf g
    obtain ⟨d,md,rfl⟩ := mem_image.mp hc
    obtain ⟨e,me,rfl⟩ := mem_image.mp hf
    exact disj d md e me x y h g
  · intro c hc
    obtain ⟨d,m,rfl⟩ := mem_image.mp hc
    exact cost d m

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
variable (ok : ℕ → Node n j → Sample n j → Prop)
    (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j)

theorem transition_cover (early : t < j) (nn : ∀ t h, 0 ≤ V t h)
    (U : Finset (Sample n j)) (g : Transition n)
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)
    (target : stableAt k (t+1) X) (lanes : ∀ i, stableAt k (t+1) (Y i))
    (fixed : ∀ i ∉ revealed b g, Y i = b.cell.lane i)
    (insideXY : ∀ d ∈ U, inside X Y d.1 d.2.1)
    (hit : ∀ d ∈ U, d ∈ members k p ok (t+1) (child k t b g d))
    (allowance value : ℚ) (pos : 0 ≤ allowance * value)
    (eval : ∀ d ∈ U, closeCost j d.2.2.2 t * V (t+1) g.history = value)
    (pay : ∀ d ∈ U, boxMass X Y * (dayWeight k d.1 d.2.1 d.2.2.1 t * carryAt k t b d) ≤
      allowance * carryAt k (t+1) (child k t b g d) d) :
    coversDay k p ok V t b U (allowance * value) := by
  let c := child k t b g
  let fee := fun d => sampleFee k t d * carryAt k t b d / carryAt k (t+1) (c d) d
  have cp (d) : 0 < carryAt k (t+1) (c d) d := zero_lt_one.trans_le (carry_one _ _ _ _)
  refine weighted_cover k p ok V t b early nn U X Y _ pos c fee ?_
    (fun d m => child_sub k t b g d X Y target lanes fixed (insideXY d m))
    (fun d _ e _ => child_overlap k t b g d e) ?_
  · intro d m
    refine ⟨div_nonneg (mul_nonneg (sample_nn k t d) (zero_le_one.trans (carry_one _ _ _ _)))
      (cp d).le,hit d m,?_⟩
    exact le_of_eq (div_mul_cancel₀ _ (cp d).ne').symm
  · intro d m
    have nv : 0 ≤ value := by rw [←eval d m]; exact mul_nonneg (close_nn _ _ _) (nn _ _)
    have le := (div_le_iff₀ (cp d)).mpr (pay d m)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right le nv)
    rw [←eval d m]
    change boxMass X Y * (fee d * V (t+1) g.history) = _
    unfold fee sampleFee paymentAt
    ring

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
