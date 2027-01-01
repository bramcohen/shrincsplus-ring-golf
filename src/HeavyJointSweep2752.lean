import HeavyJointHeads2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

theorem matching_append (pre post : List (Root X)) (K : Finset X → ℚ) :
    matchingSum (pre ++ post) K = matchingSum post (matchingSum pre K) := by
  induction pre generalizing K with
  | nil => rfl
  | cons v pre ih => exact ih (v.step K)

theorem matching_joint (pre post : List (Root X)) (v : Root X) (b P d : X → ℚ)
    (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (price : ∀ x, finalBase post (fun y => finalBase pre b y + d y) x ≤ P x)
    (ordinary : ∀ w ∈ pre ++ post, ∀ J, acquire w.coeff P J ≤ w.H * ∏ x ∈ J, w.a x)
    (first : jointHeads v P d) (R : Finset X) :
    matchingSum (pre ++ v :: post) (plain b) R ≤
      ((pre ++ v :: post).map Root.H).prod * ∏ x ∈ R, P x := by
  let c := finalBase pre b
  let g := fun y => c y + d y
  have hc (x) : 0 ≤ c x := (hb x).trans (finalBase_ge pre b x)
  have hg (x) : 0 ≤ g x := add_nonneg (hc x) (hd x)
  have gp (x) : g x ≤ P x := (finalBase_ge post g x).trans (price x)
  have cp (x) : c x ≤ P x := (le_add_of_nonneg_right (hd x)).trans (gp x)
  have before := certify_at pre b P hb cp
    (fun w hw => ordinary w (List.mem_append.mpr (Or.inl hw)))
  have after := certify_at post g P hg price
    (fun w hw => ordinary w (List.mem_append.mpr (Or.inr hw)))
  have hn : 0 ≤ (pre.map Root.H).prod :=
    List.prod_nonneg (fun x hx => by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      exact w.hh)
  have hh := mul_nonneg hn v.hh
  have cont (T : Finset X) :
      v.step (matchingSum pre (plain b)) T ≤
        (pre.map Root.H).prod * v.H * plain g T := by
    rw [mul_assoc]
    exact (v.step_le _ _ _ (matching_bound pre b hb before) T).trans
      (mul_le_mul_of_nonneg_left (joint_step v c P d hc cp first T) hn)
  rw [matching_append,matchingSum,List.map_append,List.prod_append,List.map_cons,
    List.prod_cons,← mul_assoc]
  apply (matching_aux post g hg after R _ hh _ cont).trans
  have hp : 0 ≤ (post.map Root.H).prod :=
    List.prod_nonneg (fun x hx => by
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      exact w.hh)
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod (fun x _ => (hg x).trans (finalBase_ge post g x)) (fun x _ => price x))
    (mul_nonneg hh hp)

#print axioms matching_append
#print axioms matching_joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
