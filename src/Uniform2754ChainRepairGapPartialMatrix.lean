import Uniform2754ChainRepairGapPartialFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u : ℕ} {g : Fin n → Status}
def innerMenu (b : Fin 11) (c u k : ℕ) (f : Bits 4) (d m : Mask) (V : ℕ → ℚ) (p : Pick (Fin n)) :=
  avg fun a : Fin (radix b.val) => ∑ x : Masks.Mask,
    orientation (fixedMask c d) x * ((1 / discount m) *
      V (k + load p false + load p true) *
      tallyProduct u b.val n k (load p) m f c (fun r => stripAt b c r a x))

theorem digitMatrix (b : Fin 11) (c u : ℕ) (f : Bits 4) (d m : Mask) (V : ℕ → ℚ)
    (h : Restrict b.val g) :
    (∑ l : Labeling m (Fin n),∑ x : Choices g u b.val f (role l),
      maskFee b c u g (picked x) * digitCost b c d (picked x) *
      V (activeChoices (picked x)).card) =
    ∑ p : Pick (Fin n), weight g u b.val p *
      innerMenu b c u (atAge b.val g 0).card f d m V p := by
  let F (a : Fin (radix b.val)) (x : Masks.Mask) (l : Labeling m (Fin n))
      (i : Choices g u b.val f (role l)) :=
    maskFee b c u g (picked i) * V (activeChoices (picked i)).card *
      ∏ j,stripAt b c (picked i j) a x
  refine Eq.trans (b:= avg (fun a : Fin (radix b.val) => ∑ x : Masks.Mask,
    orientation (fixedMask c d) x * ∑ l,∑ i,F a x l i)) ?_ ?_
  · unfold avg
    simp only [mul_sum]
    conv_rhs => arg 1; arg 2;ext a;rw [sum_comm]
    conv_rhs => arg 1;rw [sum_comm]
    rw [sum_div]
    refine sum_congr rfl fun l _ => ?_
    conv_rhs => arg 1;arg 2;ext a;rw [sum_comm]
    conv_rhs => arg 1;rw [sum_comm]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold digitCost avg
    rw [←mul_div_assoc,div_mul_eq_mul_div]
    refine congrArg (· / _) ?_
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => by unfold F;ring
  unfold F
  have h0 (a x) := branchFactor b c u f g m V (fun r => stripAt b c r a x) h
  simp_rw [h0]
  unfold innerMenu avg
  simp only [mul_sum,←mul_div_assoc]
  rw [←sum_div]
  conv_lhs => arg 1;arg 2;ext a;rw [sum_comm]
  conv_lhs => arg 1;rw [sum_comm]
  refine congrArg (· / _) ?_
  exact sum_congr rfl fun p _ => sum_congr rfl fun a _ => sum_congr rfl fun x _ => by ring
#print axioms digitMatrix
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
