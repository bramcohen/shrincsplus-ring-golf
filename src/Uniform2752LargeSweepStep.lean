import Uniform2752LargeSweepResidual

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A root supplies a sum of monomials and a set of possible edges.
The weights of ineligible edges vanish. -/
structure Root (X : Type) where
  coeff : Finset X → ℚ
  edge : X → X → ℚ
  a : X → ℚ
  H : ℚ
  hc : ∀ U, 0 ≤ coeff U
  hd : ∀ x y, 0 ≤ edge x y
  ha : ∀ x, 0 ≤ a x
  hh : 0 ≤ H

def plain (b : X → ℚ) (R : Finset X) := ∏ x ∈ R, b x

def Root.raise (v : Root X) (b : X → ℚ) (y : X) :=
  b y + ∑ x, v.a x * v.edge x y

open scoped Classical in
def matchings (R : Finset X) : Finset (R → Option X) :=
  univ.filter distinct

/-- Insert an older source into a fixed residual matching. A selected
tail can still receive an edge from an even earlier root. -/
def Root.step (v : Root X) (K : Finset X → ℚ) (R : Finset X) :=
  ∑ f ∈ matchings R, (∑ U : Finset X,
    if tails f ⊆ U ∧ Disjoint U R then
      v.coeff U * K (U ∪ residual R f) else 0) * edges v.edge R f

theorem edges_nonneg (v : Root X) (R : Finset X) (f : R → Option X) :
    0 ≤ edges v.edge R f := by
  refine prod_nonneg fun y _ => ?_
  cases f y with
  | none => exact zero_le_one
  | some x => exact v.hd x y.val

theorem insert_bound (v : Root X) (b : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (R : Finset X) (f : R → Option X) :
    (∑ U : Finset X, if tails f ⊆ U ∧ Disjoint U R then
        v.coeff U * plain b (U ∪ residual R f) else 0) * edges v.edge R f ≤
      acquire v.coeff b (tails f) *
        ∏ y : R, choice (fun z => b z.val) (fun x z => v.edge x z.val) y (f y) := by
  rw [← edge_product, mul_comm (edges _ _ _) (∏ y ∈ residual R f, b y),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (edges_nonneg v R f)
  rw [acquire,sum_mul]
  refine sum_le_sum fun U _ => ?_
  by_cases hu : tails f ⊆ U
  · rw [if_pos hu]
    split
    · rename_i h
      have sub : residual R f ⊆ R := filter_subset _ _
      rw [plain,prod_union (Disjoint.mono_right sub h.2),mul_assoc]
    · exact mul_nonneg (mul_nonneg (v.hc U) (prod_nonneg fun x _ => hb x))
        (prod_nonneg fun x _ => hb x)
  · simp [hu]

theorem Root.step_bound (v : Root X) (b : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (select : ∀ J, acquire v.coeff b J ≤ v.H * ∏ x ∈ J, v.a x) (R : Finset X) :
    v.step (plain b) R ≤ v.H * plain (v.raise b) R := by
  classical
  refine (sum_le_sum fun f _ => insert_bound v b hb R f).trans ?_
  rw [plain,← prod_attach]
  exact eliminate_selected (matchings R) (fun y => b y.val) (fun x y => v.edge x y.val)
    v.a v.H (acquire v.coeff b) (fun y => hb y.val) (fun x y => v.hd x y.val)
    v.ha v.hh (fun _ hf => (mem_filter.mp hf).2) select

#print axioms Root.step_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
