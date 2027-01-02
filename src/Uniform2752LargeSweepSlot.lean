import Uniform2752LargeSweepPermutation
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Uniform2752LargeSweepResidual
import Mathlib.Tactic.Positivity
import Uniform2752LargeSweepRates
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
noncomputable section


section
theorem power_perm (r z : ℚ) {xs ys : List ℚ} (p : xs.Perm ys) :
    chosen r (fun j => z^j) xs = chosen r (fun j => z^j) ys :=
  funext fun k => chosen_perm r z k (List.Perm.refl []) p

theorem ordinary_perm (r : ℚ) {xs ys : List ℚ} (p : xs.Perm ys) (z : ℚ) (k : ℕ) :
    ordinary r xs z k = ordinary r ys z k :=
  weighted_perm r (fun t => t^k) p z

variable {X : Type} [DecidableEq X]

def exactTerm (w : X → ℚ) (r : ℚ) (U : Finset X) :=
  chosen r (fun k => (0 : ℚ)^k) (U.toList.map w)

theorem exact_insert (w : X → ℚ) (r : ℚ) (x : X) (U : Finset X) (hx : x ∉ U) :
    exactTerm w r (insert x U) = incr r (w x) (exactTerm w r U) :=
  power_perm _ _ ((toList_insert hx).map w)

theorem exact_sum (w : X → ℚ) (r : ℚ) (S : Finset X) (k : ℕ) :
    ∑ U ∈ S.powerset, exactTerm w r U k = ordinary r (S.toList.map w) 0 k := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp [exactTerm,chosen,ordinary,weighted]
  | @insert x S hx ih =>
    rw [sum_powerset_insert hx,ih,ordinary_perm r ((toList_insert hx).map w)]
    have rest : ∑ U ∈ S.powerset, exactTerm w r (insert x U) k =
        incr r (w x) (ordinary r (S.toList.map w) 0) k := by
      trans ∑ U ∈ S.powerset, incr r (w x) (exactTerm w r U) k
      · refine sum_congr rfl fun U hU => ?_
        rw [exact_insert w r x U (fun h => hx (mem_powerset.mp hU h))]
      · simp only [incr,← ih,mul_sum]
        rw [sum_comm]
    rw [rest,incr_ordinary,List.map_cons]
    simp only [ordinary,weighted]
    ring
end

section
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
  rw [power_perm r 0 (perm.map w),List.map_append,chosen_append]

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
end

variable {X : Type} [DecidableEq X] [Fintype X]

def largeCoeff (B : Finset X) (U : Finset X) : ℚ :=
  ∑ x ∈ B, if U = {x} then 1 else 0

theorem large_acquire (B J : Finset X) (p : ℚ) :
    acquire (largeCoeff B) (fun _ => p) J =
      ∑ x ∈ B, if J ⊆ {x} then p else 0 := by
  unfold acquire largeCoeff
  rw [← sum_filter]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : J ⊆ {x}
  · rw [if_pos h,sum_eq_single_of_mem ({x} : Finset X) (mem_filter.mpr ⟨mem_univ _,h⟩)]
    · simp
    · intro U _ ne
      simp [ne]
  · rw [if_neg h]
    refine sum_eq_zero fun U hU => ?_
    have ne : U ≠ {x} := by
      intro eq
      subst U
      exact h (mem_filter.mp hU).2
    simp [ne]

theorem large_cost (B J : Finset X) (p : ℚ) :
    acquire (largeCoeff B) (fun _ => p) J =
      if J = ∅ then B.card * p else if Disjoint J B then 0 else
        if J.card = 1 then p else 0 := by
  rw [large_acquire]
  by_cases he : J = ∅
  · simp [he]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  rw [if_neg he]
  by_cases hd : Disjoint J B
  · rw [if_pos hd]
    refine sum_eq_zero fun y hy => if_neg ?_
    intro hy'
    exact disjoint_left.mp hd hx ((mem_singleton.mp (hy' hx)).symm ▸ hy)
  rw [if_neg hd]
  by_cases hc : J.card = 1
  · obtain ⟨y,rfl⟩ := card_eq_one.mp hc
    have hy : y ∈ B := by simpa using hd
    simp [hy]
  · rw [if_neg hc]
    refine sum_eq_zero fun y hy => if_neg ?_
    intro hs
    have eq : J = {y} := Subset.antisymm hs (singleton_subset_iff.mpr
      (by rwa [← mem_singleton.mp (hs hx)]))
    exact hc (by simp [eq])
variable {X : Type} [DecidableEq X] [Fintype X]

def Markers.coeff (s : Markers X) (c : ℚ) (d : ℕ) (U : Finset X) :=
  largeCoeff s.big U + shortCoeff s.small s.weight d U / (2048*c)^d

theorem Markers.coeff_nonneg (s : Markers X) (c : ℚ) (d : ℕ) (hc : 0 ≤ c)
    (hw : ∀ x, 0 ≤ s.weight x) (U : Finset X) : 0 ≤ s.coeff c d U := by
  refine add_nonneg (sum_nonneg fun x _ => ?_) (div_nonneg ?_ (by positivity))
  · split <;> norm_num
  · unfold shortCoeff
    split
    · exact exact_nonneg _ hw _ _
    · exact le_rfl

theorem Markers.split (s : Markers X) (r c : ℚ) (d : ℕ) (J : Finset X) :
    acquire (s.coeff c d) (fun _ => r/2048) J =
      acquire (largeCoeff s.big) (fun _ => r/2048) J +
        acquire (shortCoeff s.small s.weight d) (fun _ => r/2048) J / (2048*c)^d := by
  unfold acquire
  rw [sum_div,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : J ⊆ U <;> simp [h,coeff,add_mul,div_mul_eq_mul_div]

theorem Markers.large_unit (r c : ℚ) (d : ℕ) (hd : 0 < d) (hc : 0 < c) :
    r / 2048 = Markers.Y r c d / (2048*c)^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Markers.Y,Nat.succ_sub_one,mul_pow,pow_succ (2048 : ℚ)]
  field_simp

theorem Markers.acquire_eq (s : Markers X) (r c : ℚ) (d : ℕ) (J : Finset X)
    (hd : 0 < d) (hc : 0 < c) (five : s.big.card = 5) (dis : Disjoint s.big s.small) :
    acquire (s.coeff c d) (fun _ => r/2048) J = s.price r c d J := by
  rw [s.split,large_cost,price,selected]
  by_cases h : Disjoint J s.big
  · have sub : J ⊆ s.small := fun x hx => s.full x (disjoint_left.mp h hx)
    rw [short_acquire _ _ _ _ _ sub]
    by_cases he : J = ∅
    · subst J
      simp only [if_true,five,Nat.cast_ofNat,N,V]
      rw [large_unit r c d hd hc,add_div,mul_div_assoc]
    · simp [h,he,V]
  · have ne : J ≠ ∅ := by intro eq; simp [eq] at h
    have zero : acquire (shortCoeff s.small s.weight d) (fun _ => r/2048) J = 0 := by
      refine sum_eq_zero fun U _ => ?_
      by_cases sub : J ⊆ U
      · have bad : ¬ U ⊆ s.small := fun hu => h (dis.symm.mono_left (sub.trans hu))
        simp [shortCoeff,bad]
      · simp [sub]
    rw [zero]
    by_cases one : J.card = 1 <;> simp [ne,h,one,large_unit r c d hd hc]

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
