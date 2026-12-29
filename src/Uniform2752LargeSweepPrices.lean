import Uniform2752LargeSweepMatching

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem acquire_mono (v : Root X) (J : Finset X) {b P : X → ℚ}
    (hb : ∀ x, 0 ≤ b x)
    (le : ∀ U, v.coeff U ≠ 0 → ∀ x ∈ U, b x ≤ P x) :
    acquire v.coeff b J ≤ acquire v.coeff P J := by
  refine sum_le_sum fun U _ => ?_
  by_cases hz : v.coeff U = 0
  · simp [hz]
  · split
    · exact mul_le_mul_of_nonneg_left (prod_le_prod (fun x _ => hb x) (le U hz)) (v.hc U)
    · exact le_rfl

theorem finalBase_ge (vs : List (Root X)) (b : X → ℚ) (x : X) :
    b x ≤ finalBase vs b x := by
  induction vs generalizing b with
  | nil => exact le_rfl
  | cons v vs ih =>
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun y _ =>
      mul_nonneg (v.ha y) (v.hd y x))) (ih (v.raise b))

theorem certify_at (vs : List (Root X)) (b P : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (price : ∀ x, finalBase vs b x ≤ P x)
    (select : ∀ v ∈ vs, ∀ J, acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x) :
    certified vs b := by
  induction vs generalizing b with
  | nil => trivial
  | cons v vs ih =>
    constructor
    · intro J
      exact (acquire_mono v J hb (P := P)
        (fun _ _ x _ => (finalBase_ge (v::vs) b x).trans (price x))).trans
          (select v (by simp) J)
    · exact ih (v.raise b) (fun y => add_nonneg (hb y)
        (sum_nonneg fun x _ => mul_nonneg (v.ha x) (v.hd x y))) price
        (fun w hw => select w (List.mem_cons_of_mem _ hw))

/-- A single deterministic price array suffices for each source and
the remaining contacts. It is chosen before the physical draw. -/
theorem priced_matching (vs : List (Root X)) (b P : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (price : ∀ x, finalBase vs b x ≤ P x)
    (select : ∀ v ∈ vs, ∀ J, acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x)
    (R : Finset X) :
    matchingSum vs (plain b) R ≤ (vs.map Root.H).prod * ∏ x ∈ R, P x := by
  refine (matching_bound vs b hb (certify_at vs b P hb price select) R).trans ?_
  have hs : 0 ≤ (vs.map Root.H).prod := by
    clear price select
    induction vs with
    | nil => exact zero_le_one
    | cons v vs ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul_nonneg v.hh ih
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun x _ => (hb x).trans (finalBase_ge vs b x)) (fun x _ => price x)) hs

#print axioms priced_matching
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
