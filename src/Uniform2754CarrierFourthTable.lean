import Uniform2754CarrierFourthFull
import Uniform2754CarrierFourthOutput

/-! The checked cap applies to every table whose entries on the
target interval are dominated by the physical raw paths. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset Polynomial _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
noncomputable section
set_option maxHeartbeats 2000000

def pathTable (T : Table) (k u : ℕ) (lo hi : ℕ → ℕ) (r : FourthMenu) (ws : List ℕ) : Table :=
  fun z => if (indices ws).2.1 = r.menu.input.e then
    ∑ i ∈ range (r.a+1), blockTable T (block r k i ws) (lo r.group) (hi r.group) u z
  else 0

def menuTable (T : Table) (k u : ℕ) (lo hi : ℕ → ℕ) (r : FourthMenu) : Table :=
  fun z => ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathTable T k u lo hi r ws z).sum

def rowTable (T : Table) (k u : ℕ) (lo hi : ℕ → ℕ) (rs : List FourthMenu) : Table :=
  fun z => (rs.map fun r => menuTable T k u lo hi r z).sum

theorem project_path (T : Table) (k u a b : ℕ) (lo hi : ℕ → ℕ) (y : ℕ)
    (r : FourthMenu) (ws : List ℕ) :
    (output (states k u a b) (pathTable T k u lo hi r ws)).coeff y =
      path T r k u a b (lo r.group) (hi r.group) y ws := by
  by_cases h : (indices ws).2.1 = r.menu.input.e
  · unfold pathTable
    simp only [path,h,if_true]
    rw [output_sum _ _ (fun i => blockTable T (block r k i ws) (lo r.group) (hi r.group) u)]
    exact sum_congr rfl fun i _ => output_block T (block r k i ws) _ _ _ _ _ _
  · simp [output_coeff,pathTable,path,h]

theorem project_row (T : Table) (k u a b : ℕ) (lo hi : ℕ → ℕ) (y : ℕ)
    (rs : List FourthMenu) :
    (output (states k u a b) (rowTable T k u lo hi rs)).coeff y =
      physical T k u a b lo hi y rs := by
  unfold rowTable
  rw [output_list _ _ (menuTable T k u lo hi),physical]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  unfold menuTable
  rw [output_list _ _ (pathTable T k u lo hi r),menu]
  simp only [project_path]

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem table_cap (T U : Table) (n k u a b : ℕ) (lo hi : ℕ → ℕ) (y : ℕ)
    (rs : List FourthMenu) (ok : rs.all (valid n k u a b) = true)
    (pay : ∀ r ∈ rs, Paid T r (k+u) (lo r.group) (hi r.group))
    (cover : ∀ z ∈ states k u a b, U z * 2^672 ≤ rowTable T k u lo hi rs z)
    (cap : ℚ) (paid : FourthMenu.row (k+u) (min u b) y rs / 2^816 ≤ cap) :
    (output (states k u a b) U).coeff y ≤ cap := by
  refine le_trans ?_ paid
  rw [le_div_iff₀ (by positivity),show (816:ℕ) = 672+144 by decide,pow_add,← mul_assoc]
  refine le_trans ?_ (physical_le T n k u a b lo hi y rs ok pay)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← project_row,output_coeff,output_coeff,sum_mul]
  refine sum_le_sum fun z hz => ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (cover z hz) (two_nonneg z y)

#print axioms table_cap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
