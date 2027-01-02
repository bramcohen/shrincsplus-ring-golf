import Uniform2752LargeFirstReadHeadDiscount
import Uniform2752LargeFirstReadJointMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y : Type} [Fintype X] [DecidableEq X]

theorem named_direct (D : Finset Y) (site A B : Y → Finset X) (fee : Y → ℚ)
    (p : X → ℚ) (e : X → X → ℚ) (a : Y → X → ℚ) (H : ℚ) (u d : X → ℚ)
    (nn : ∀ x y, 0 ≤ e x y) (nd : ∀ y, 0 ≤ d y)
    (cost : ∀ y ∈ D, 0 ≤ fee y * plain p (site y))
    (cover : ∀ y ∈ D, site y ⊆ A y ∪ B y)
    (ha : ∀ y ∈ D, ∀ x, 1 ≤ a y x)
    (cap : ∀ y ∈ D, ∀ z, ∑ x ∈ B y, e x z / a y x ≤ d z)
    (pay : ∀ W : Finset X,
      ∑ y ∈ D, fee y * plain p (site y) * (∏ x ∈ B y, a y x) * assignCost e W (A y) ≤
        H * ∏ z ∈ W, u z) :
    namedHeads D site fee p e H (fun z => u z + d z) := by
  intro S
  refine le_trans (sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (assign_split e nn S _ _ _ (cover y hy)) (cost y hy)) ?_
  simp_rw [mul_sum]
  rw [sum_comm,prod_add,mul_sum]
  refine sum_le_sum fun W _ => ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pay W)
    (prod_nonneg fun z _ => nd z))
  rw [sum_mul]
  refine sum_le_sum fun y hy => ?_
  have le := direct_bound e nn (S \ W) (B y) (a y) d (ha y hy) (fun z _ => cap y hy z)
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left le (assign_nonneg e nn W (A y))) (cost y hy)).trans
      (le_of_eq (by ring))
end
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X Y : Type} [Fintype X] [DecidableEq X]

theorem named_active (D L : Finset Y) (sub : L ⊆ D)
    (site A B : Y → Finset X) (fee : Y → ℚ) (p : X → ℚ)
    (e : X → X → ℚ) (s : Y → ℚ) (H : ℚ) (u d : X → ℚ)
    (nn : ∀ x y, 0 ≤ e x y) (nd : ∀ y, 0 ≤ d y)
    (off : ∀ y ∈ D, y ∉ L → fee y = 0)
    (cost : ∀ y ∈ L, 0 ≤ fee y * plain p (site y))
    (cover : ∀ y ∈ L, site y ⊆ A y ∪ B y)
    (direct : ∀ y ∈ L, ∀ S, assignCost e S (B y) ≤ s y * ∏ x ∈ S, d x)
    (pay : ∀ W : Finset X,
      ∑ y ∈ L, fee y * plain p (site y) * s y * assignCost e W (A y) ≤
        H * ∏ z ∈ W, u z) :
    namedHeads D site fee p e H (fun z => u z + d z) := by
  intro S
  rw [← sum_subset sub (fun y hy out => by rw [off y hy out,zero_mul,zero_mul])]
  refine le_trans (sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_left (assign_split e nn S _ _ _ (cover y hy)) (cost y hy)) ?_
  simp_rw [mul_sum]
  rw [sum_comm,prod_add,mul_sum]
  refine sum_le_sum fun W _ => ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pay W)
    (prod_nonneg fun z _ => nd z))
  rw [sum_mul]
  refine sum_le_sum fun y hy => ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (direct y hy (S \ W)) (assign_nonneg e nn W (A y)))
    (cost y hy)).trans (le_of_eq (by ring))
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
