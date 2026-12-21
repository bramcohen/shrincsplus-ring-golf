import Uniform2754CarrierThirdFull
import Uniform2754CarrierThirdPositive

/-! Reduce a moment cap to pointwise comparisons on the complete
target bands. The continuation table here may be any physical roll. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset Polynomial _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open _root_.Uniform2754.CarrierThird
noncomputable section
set_option maxHeartbeats 2000000

def project (Z : Finset Census) (T : Table) :=
  ∑ z ∈ Z, scalar (T z) * moment A B (D+2*S) D z

def pathTable (r : ThirdMenu) (L k : ℕ) (ws : List ℕ) (z : Census) :=
  if (indices ws).2.1 = r.menu.input.e then
    ∑ x ∈ range (L+1), ∑ i ∈ range (r.a+1), ∑ b ∈ range (L+1), ∑ c ∈ range (L+1),
      r.incoming L i x b c * lane false (block r k i ws) (source (block r k i ws) x b c) z
  else 0

def menuTable (L k : ℕ) (r : ThirdMenu) (z : Census) :=
  ((_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a).map fun ws => pathTable r L k ws z).sum

def rowTable (L k : ℕ) (rs : List ThirdMenu) (z : Census) :=
  (rs.map fun r => menuTable L k r z).sum

theorem project_list {α : Type} (Z : Finset Census) (xs : List α) (f : α → Table) :
    project Z (fun z => (xs.map fun x => f x z).sum) = (xs.map fun x => project Z (f x)).sum := by
  induction xs with
  | nil => simp [project]
  | cons x xs ih =>
    simp only [project,List.map_cons,List.sum_cons,map_add,add_mul,sum_add_distrib] at ih ⊢
    rw [ih]

theorem project_path (r : ThirdMenu) (L k : ℕ) (ws : List ℕ) (Z : Finset Census) :
    project Z (pathTable r L k ws) = charged scalar A B S D Z r L k ws := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · simp only [project,pathTable,charged,hit,if_true,physicalPath,physical,map_sum,
      sum_mul,mul_sum,map_mul,mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  · simp [project,pathTable,charged,hit]

theorem project_row (L k : ℕ) (rs : List ThirdMenu) (Z : Finset Census) :
    project Z (rowTable L k rs) = (rs.map (menuCost scalar A B S D Z L k)).sum := by
  unfold rowTable
  rw [project_list Z rs (menuTable L k)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  unfold menuTable menuCost
  rw [project_list Z _ (pathTable r L k)]
  simp only [project_path]

def tableMoment (T : Table) (k h lo hi s t : ℕ) :=
  ((bands h lo hi).map fun p =>
    (((project (targets k h p) T).coeff t).coeff s)).sum

theorem project_coeff (Z : Finset Census) (T : Table) (s t : ℕ) :
    (((project Z T).coeff t).coeff s) =
      ∑ z ∈ Z, T z * (((moment A B (D+2*S) D z).coeff t).coeff s) := by
  simp only [project,finsetSum_coeff,scalar,RingHom.comp_apply,coeff_C_mul]

theorem table_bound (L k h lo hi s t : ℕ) (rows : ℕ → List ThirdMenu) (T : Table)
    (pay : ∀ p ∈ bands h lo hi, ∀ z ∈ targets k h p, T z * 2^816 ≤ rowTable L k (rows p) z) :
    tableMoment T k h lo hi s t * 2^816 ≤
      (((bill L k h lo hi rows (targets k h)).coeff t).coeff s) := by
  unfold tableMoment bill
  generalize bands h lo hi = ps at *
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons,add_mul,List.map_cons,List.sum_cons,coeff_add,coeff_add]
    refine add_le_add ?_ (ih fun q hq => pay q (by simp [hq]))
    rw [← project_row,project_coeff,project_coeff,sum_mul]
    refine sum_le_sum fun z hz => ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (pay p (by simp) z hz)
      (moments_pos z.a z.b z.c z.d t s)

#print axioms table_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
