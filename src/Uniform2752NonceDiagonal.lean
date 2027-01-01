import Uniform2752NonceMean

/-! The same-input contribution is the diagonal, retained even under clipping.
See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

variable {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq I] [DecidableEq Y]
    (u w : I → ℝ) (g : I → Y)

theorem regroup {Z : Type} [Fintype Z] (f : Z → I → I → ℝ) :
    (∑ z, ∑ i, ∑ j, f z i j) = ∑ i, ∑ j, ∑ z, f z i j := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem bucketProduct :
    (∑ y, mass u g y * mass w g y) =
      ∑ i, ∑ j, if g i = g j then u i * w j else 0 := by
  simp only [mass,sum_mul]
  simp only [mul_sum]
  rw [regroup]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (g i)]
  · by_cases eq : g i = g j
    · simp [eq]
    · simp [eq,Ne.symm eq]
  · intro y _ ne
    simp [Ne.symm ne]
  · simp

theorem diagonal :
    (∑ y, mass u g y * mass w g y) - ∑ i, u i * w i = offDiag u w g := by
  rw [bucketProduct,sub_eq_iff_eq_add]
  unfold offDiag
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have e : u i * w i = ∑ j, if i = j then u i * w j else 0 := by simp
  rw [e,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : i = j
  · subst j; simp
  · simp [eq]

theorem clippedLe (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) :
    clipped u w g ≤ offDiag u w g := by
  rw [← diagonal]
  unfold clipped
  apply sub_le_sub_right
  refine sum_le_sum fun y _ => ?_
  have nn : 0 ≤ cap := by unfold cap fee; positivity
  have nw : 0 ≤ mass w g y := sum_nonneg fun j _ => by split <;> simp [hw]
  have nu : 0 ≤ mass u g y := sum_nonneg fun j _ => by split <;> simp [hu]
  exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min nn nw) nu

theorem massLimit (bound : ∀ i, u i ≤ 2^20 * fee) (y : Y)
    (few : (univ.filter (fun i => g i = y)).card ≤ 2048) : mass u g y ≤ cap := by
  unfold mass
  rw [← sum_filter]
  refine (sum_le_sum fun i _ => bound i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have small : ((univ.filter (fun i => g i = y)).card : ℝ) ≤ 2048 := by exact_mod_cast few
  refine (mul_le_mul_of_nonneg_right small (by unfold fee; positivity)).trans ?_
  norm_num [fee,cap]

theorem exactClip (bu : ∀ i, u i ≤ 2^20 * fee) (bw : ∀ i, w i ≤ 2^20 * fee)
    (few : ∀ y, (univ.filter (fun i => g i = y)).card ≤ 2048) :
    clipped u w g = offDiag u w g := by
  unfold clipped
  simp_rw [show ∀ y, min cap (mass u g y) = mass u g y from
    fun y => min_eq_right (massLimit u g bu y (few y)),
    show ∀ y, min cap (mass w g y) = mass w g y from
    fun y => min_eq_right (massLimit w g bw y (few y))]
  exact diagonal u w g

#print axioms regroup
#print axioms bucketProduct
#print axioms diagonal
#print axioms clippedLe
#print axioms massLimit
#print axioms exactClip
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
