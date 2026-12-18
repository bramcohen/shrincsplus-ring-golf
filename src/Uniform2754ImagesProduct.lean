import Uniform2754ImagesFiber
namespace Alias29.U2754.Images
open Alias29.Images.FieldTree Finset Short2755.Windows
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

structure Group where
  l : ℕ
  g : ℕ
  valid : g < nGrps l

def density (j : Group) (a : List ℕ) : ℚ :=
  ((fiber j.l j.g a).card:ℚ) * modulus j.l j.g / raw j.l j.g

theorem density_le (j : Group) (a : List ℕ) : density j a ≤ 1+1/2^127 := by
  have p : 0 < (raw j.l j.g:ℚ) := by unfold raw; positivity
  have f := fiberRate j.l j.g j.valid a
  have r : ((fiber j.l j.g a).card:ℚ) * modulus j.l j.g * 2^127 ≤
      (raw j.l j.g:ℚ) * (2^127+1) := by exact_mod_cast f
  rw [density,div_le_iff₀ p]
  linarith only [r]

theorem joint_le {I : Type} [Fintype I] (groups : I → Group) (a : I → List ℕ)
    (small : Fintype.card I ≤ 4*2^40) :
    (∏ i, density (groups i) (a i)) ≤ biasFactor := by
  calc
    _ ≤ ∏ _ : I, (1+1/2^127:ℚ) :=
      prod_le_prod (fun _ _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (fun i _ => density_le (groups i) (a i))
    _ ≤ biasFactor := by rw [prod_const,card_univ]; exact budget _ small

theorem pay_le {I X : Type} [Fintype I] (groups : I → Group)
    (small : Fintype.card I ≤ 4*2^40) (s : Finset X) (a : X → I → List ℕ)
    (pay : X → ℚ) (p : ∀ x ∈ s,0 ≤ pay x) :
    (∑ x ∈ s,(∏ i, density (groups i) (a x i)) * pay x) ≤ biasFactor * ∑ x ∈ s,pay x := by
  rw [mul_sum]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (joint_le groups (a x) small) (p x hx)
#print axioms pay_le
end
end Alias29.U2754.Images
