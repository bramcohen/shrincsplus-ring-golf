import Uniform2752LargeSweepFlat
import Uniform2752LargeSweepPrices

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} [Fintype X] [DecidableEq X]

set_option maxHeartbeats 1300000

def Root.simultaneous (v : Root X) (b inc : X → ℚ) :=
  ∀ R : Finset X, ∀ T ∈ R.powerset,
    (∑ f ∈ matchings R with residual R f = T,
       acquire v.coeff b (tails f) * edges v.edge R f) ≤
      v.H * ∏ y ∈ R \ T, inc y

theorem Root.joint_step (v : Root X) (b inc : X → ℚ) (hb : ∀ x, 0 ≤ b x)
    (check : v.simultaneous b inc) (R : Finset X) :
    v.step (plain b) R ≤ v.H * plain (fun x => b x + inc x) R := by
  refine (sum_le_sum fun f _ => insert_bound v b hb R f).trans ?_
  have sub (f) (_ : f ∈ matchings R) : residual R f ∈ R.powerset :=
    mem_powerset.mpr (filter_subset _ _)
  rw [← sum_fiberwise_of_maps_to sub,plain,prod_add,mul_sum]
  refine sum_le_sum fun T hT => ?_
  have le := mul_le_mul_of_nonneg_left (check R T hT)
    (prod_nonneg (s := T) fun x _ => hb x)
  rw [mul_left_comm _ v.H,mul_sum] at le
  refine le_of_eq_of_le (sum_congr rfl ?_) le
  intro f hf
  rw [← edge_product,(mem_filter.mp hf).2]
  ac_rfl

theorem matching_append (left right : List (Root X)) (K : Finset X → ℚ) :
    matchingSum (left ++ right) K = matchingSum right (matchingSum left K) := by
  induction left generalizing K with
  | nil => rfl
  | cons v vs ih => exact ih (v.step K)

theorem mass_nonneg (vs : List (Root X)) : 0 ≤ (vs.map Root.H).prod := by
  induction vs with
  | nil => exact zero_le_one
  | cons v vs ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg v.hh ih

/-- Ordinary roots use separate tail bounds. The distinguished root
uses the simultaneous estimate once, between the two ordinary sums. -/
theorem matching_mixed (left right : List (Root X)) (v : Root X)
    (b inc : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (before : certified left b)
    (joint : v.simultaneous (finalBase left b) inc)
    (after : certified right (fun x => finalBase left b x + inc x)) (R : Finset X) :
    matchingSum (left ++ v :: right) (plain b) R ≤
      (left.map Root.H).prod * v.H * (right.map Root.H).prod *
        plain (finalBase right (fun x => finalBase left b x + inc x)) R := by
  have nn (x) := (hb x).trans (finalBase_ge left b x)
  rw [matching_append,matchingSum]
  apply matching_aux right _ (fun x => add_nonneg (nn x) (hi x)) after R _
    (mul_nonneg (mass_nonneg left) v.hh)
  intro T
  rw [mul_assoc]
  exact (v.step_le (matchingSum left (plain b)) _ _ (matching_bound left b hb before) T).trans
    (mul_le_mul_of_nonneg_left (v.joint_step _ inc nn joint T) (mass_nonneg left))

def selective (v : Root X) (P : X → ℚ) :=
  ∀ J, acquire v.coeff P J ≤ v.H * ∏ x ∈ J, v.a x

theorem mixed_limit (left right : List (Root X)) (v : Root X)
    (b inc P : X → ℚ) (hb : ∀ x, 0 ≤ b x) (hi : ∀ x, 0 ≤ inc x)
    (price : ∀ x, finalBase right (fun x => finalBase left b x + inc x) x ≤ P x)
    (ord : ∀ u ∈ left ++ right, selective u P)
    (joint : v.simultaneous P inc) (R : Finset X) :
    matchingSum (left ++ v :: right) (plain b) R ≤
      (left.map Root.H).prod * v.H * (right.map Root.H).prod * plain P R := by
  let c := fun x => finalBase left b x + inc x
  have lower (x) : finalBase left b x ≤ P x :=
    (le_add_of_nonneg_right (hi x)).trans ((finalBase_ge right c x).trans (price x))
  have nn (x) := (hb x).trans (finalBase_ge left b x)
  have hc (x) : 0 ≤ c x := add_nonneg (nn x) (hi x)
  have first : v.simultaneous (finalBase left b) inc := by
    intro S T hT
    refine le_trans (sum_le_sum fun f _ => ?_) (joint S T hT)
    exact mul_le_mul_of_nonneg_right (acquire_mono v _ nn (fun _ _ x _ => lower x))
      (edges_nonneg v S f)
  have hl := certify_at left b P hb lower (fun u hu => ord u (List.mem_append_left _ hu))
  have hr := certify_at right c P hc price (fun u hu => ord u (List.mem_append_right _ hu))
  apply (matching_mixed left right v b inc hb hi hl first hr R).trans
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun x _ => (hc x).trans (finalBase_ge right c x)) (fun x _ => price x))
    (mul_nonneg (mul_nonneg (mass_nonneg left) v.hh) (mass_nonneg right))

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
