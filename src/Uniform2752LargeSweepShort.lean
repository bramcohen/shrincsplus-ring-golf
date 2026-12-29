import Uniform2752LargeSweepExpansion
import Uniform2752LargeSweepResidual
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section

variable {X : Type} [DecidableEq X]

theorem term_union (w : X → ℚ) (r : ℚ) (J U : Finset X) (h : Disjoint J U) :
    exactTerm w r (J ∪ U) = chosen r (exactTerm w r U) (J.toList.map w) := by
  have nd : (J.toList ++ U.toList).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_toList _,nodup_toList _,?_⟩
    intro x hx y hy eq
    subst y
    exact disjoint_left.mp h (mem_toList.mp hx) (mem_toList.mp hy)
  have perm : (J ∪ U).toList.Perm (J.toList ++ U.toList) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) nd).mpr
    simp
  unfold exactTerm
  rw [chosen_perm r 0 (perm.map w),List.map_append,chosen_append]

theorem chosen_sum {Y : Type} (r : ℚ) (m : Y → ℕ → ℚ) (T : Finset Y)
    (ws : List ℚ) (k : ℕ) :
    ∑ y ∈ T, chosen r (m y) ws k = chosen r (fun j => ∑ y ∈ T, m y j) ws k := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    simp only [chosen,incr,← ih,mul_sum]
    rw [sum_comm]

theorem exact_selected (w : X → ℚ) (r : ℚ) (S J : Finset X) (k : ℕ) :
    ∑ U ∈ (S \ J).powerset, exactTerm w r (J ∪ U) k =
      chosen r (ordinary r (((S \ J).toList).map w) 0) (J.toList.map w) k := by
  trans ∑ U ∈ (S \ J).powerset, chosen r (exactTerm w r U) (J.toList.map w) k
  · refine sum_congr rfl fun U hU => ?_
    have dis : Disjoint J U := by
      exact disjoint_left.mpr fun x hx hu => (mem_sdiff.mp (mem_powerset.mp hU hu)).2 hx
    rw [term_union w r J U dis]
  · rw [chosen_sum]
    simp only [exact_sum]
variable {X : Type} [DecidableEq X]

theorem chosen_scale (r : ℚ) (ws : List ℚ) (k : ℕ) :
    chosen r (fun j => (0:ℚ)^j) ws k =
      chosen 2048 (fun j => (0:ℚ)^j) ws k * (r/2048)^ws.length := by
  induction ws generalizing k with
  | nil => simp [chosen]
  | cons w ws ih =>
    simp only [chosen,incr,ih,List.length_cons,pow_succ,sum_mul]
    exact sum_congr rfl fun i _ => by ring

theorem exact_scale (w : X → ℚ) (r : ℚ) (U : Finset X) (k : ℕ) :
    exactTerm w 2048 U k * (∏ _x ∈ U, r / 2048) = exactTerm w r U k := by
  simpa only [exactTerm,List.length_map,length_toList,prod_const] using (chosen_scale r (U.toList.map w) k).symm

theorem exact_nonneg (w : X → ℚ) (hw : ∀ x, 0 ≤ w x) (U : Finset X) (k : ℕ) :
    0 ≤ exactTerm w 2048 U k := by
  induction U using Finset.induction_on generalizing k with
  | empty => simp [exactTerm,chosen]
  | @insert x U hx ih =>
    rw [exact_insert w 2048 x U hx,incr]
    refine sum_nonneg fun i _ => mul_nonneg ?_ (ih _)
    have := hw x
    positivity
variable {X : Type} [DecidableEq X] [Fintype X]

def shortCoeff (S : Finset X) (w : X → ℚ) (k : ℕ) (U : Finset X) :=
  if U ⊆ S then exactTerm w 2048 U k else 0

theorem short_acquire (S J : Finset X) (w : X → ℚ) (k : ℕ) (r : ℚ) (h : J ⊆ S) :
    acquire (shortCoeff S w k) (fun _ => r / 2048) J =
      chosen r (ordinary r (((S \ J).toList).map w) 0) (J.toList.map w) k := by
  rw [← exact_selected]
  let T := (S \ J).powerset
  have sub (U) (hu : U ∈ T) : U ⊆ S \ J := mem_powerset.mp hu
  have cancel (U) (hu : U ∈ T) : (J ∪ U) \ J = U :=
    union_sdiff_cancel_left (disjoint_sdiff.mono_right (sub U hu))
  have inj : Set.InjOn (fun U => J ∪ U) (↑T) := by
    intro U hu V hv eq
    exact (cancel U hu).symm.trans ((congrArg (fun W => W \ J) eq).trans (cancel V hv))
  unfold acquire
  trans ∑ U ∈ T.image (fun U => J ∪ U),
    if J ⊆ U then shortCoeff S w k U * ∏ _x ∈ U, r / 2048 else 0
  · symm
    refine sum_subset (subset_univ _) fun U _ hn => ?_
    by_cases hj : J ⊆ U
    · have ns : ¬ U ⊆ S := by
        intro u
        apply hn
        refine mem_image.mpr ⟨U \ J,mem_powerset.mpr ?_,union_sdiff_of_subset hj⟩
        intro x hx
        exact mem_sdiff.mpr ⟨u (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      simp [shortCoeff,ns]
    · simp [hj]
  · rw [sum_image inj]
    refine sum_congr rfl fun U hu => ?_
    have hs : J ∪ U ⊆ S := union_subset h ((sub U hu).trans sdiff_subset)
    rw [if_pos subset_union_left,shortCoeff,if_pos hs,exact_scale]

#print axioms short_acquire
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
