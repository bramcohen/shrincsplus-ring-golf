import Uniform2752LargeSweepPrices

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem finalBase_sum (vs : List (Root X)) (b : X → ℚ) (y : X) :
    finalBase vs b y = b y + (vs.map fun v => ∑ x, v.a x * v.edge x y).sum := by
  induction vs generalizing b with
  | nil => simp [finalBase]
  | cons v vs ih =>
    rw [finalBase,ih,Root.raise,List.map_cons,List.sum_cons,add_assoc]

theorem finalBase_mono {us vs : List (Root X)} (sub : us.Sublist vs)
    {b c : X → ℚ} (le : ∀ y, b y ≤ c y) (y : X) :
    finalBase us b y ≤ finalBase vs c y := by
  induction sub generalizing b c with
  | slnil => exact le y
  | cons v _ ih =>
    exact ih (b := b) (c := v.raise c) (fun z =>
      (le z).trans (le_add_of_nonneg_right
        (sum_nonneg fun x _ => mul_nonneg (v.ha x) (v.hd x z))))
  | cons_cons v _ ih =>
    exact ih (b := v.raise b) (c := v.raise c) (fun z => add_le_add (le z) le_rfl)

/-- Compute the incoming upper bound for every candidate date once.
A resolved slot can subsequently be removed without repricing. -/
theorem unresolved_bound (all : List (Root X)) (b P : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (price : ∀ y, b y + (all.map fun v => ∑ x, v.a x * v.edge x y).sum ≤ P y)
    (select : ∀ v ∈ all, ∀ J, acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x)
    {us : List (Root X)} (sub : us.Sublist all) (R : Finset X) :
    matchingSum us (plain b) R ≤ (us.map Root.H).prod * ∏ x ∈ R, P x := by
  refine priced_matching us b P hb ?_ (fun v hv => select v (sub.subset hv)) R
  intro y
  exact (finalBase_mono sub (b := b) (c := b) (fun _ => le_rfl) y).trans
    ((finalBase_sum all b y).le.trans (price y))

#print axioms unresolved_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
