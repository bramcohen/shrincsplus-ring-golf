import Uniform2752LargeFirstReadRootOrder

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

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

#print axioms mixed_limit
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
