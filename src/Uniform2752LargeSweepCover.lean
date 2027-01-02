import Uniform2752LargeSweepCompare
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Uniform2752LargeSweepResidual
import Mathlib.Tactic.Positivity
import Uniform2752LargeSweepTails
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
noncomputable section
set_option autoImplicit false
open Finset
/-- The selected-site calculation may enumerate sorted weight multisets.
An equal weight at two positions is still counted twice. -/
theorem mixed_perm (r : ℚ) (F : ℚ → ℚ) {u v : List ℚ} (h : u.Perm v) (z : ℚ) :
    mixed r F u z = mixed r F v z := by
  induction h generalizing z with
  | nil => rfl
  | cons w _ ih => simp only [mixed,ih]
  | swap a b l =>
    simp only [mixed]
    rw [add_right_comm z (2048*b) (2048*a)]
    ring
  | trans _ _ ih1 ih2 => exact (ih1 z).trans (ih2 z)

theorem weighted_perm (r : ℚ) (F : ℚ → ℚ) {u v : List ℚ} (h : u.Perm v) (z : ℚ) :
    weighted r F u z = weighted r F v z := by
  induction h generalizing z with
  | nil => rfl
  | cons w _ ih => simp only [weighted,ih]
  | swap a b l =>
    simp only [weighted]
    rw [add_right_comm z (2048*b) (2048*a)]
    ring
  | trans _ _ ih1 ih2 => exact (ih1 z).trans (ih2 z)

theorem chosen_perm (r : ℚ) (z : ℚ) (k : ℕ) {ws ws' sites sites' : List ℚ}
    (hw : ws.Perm ws') (hs : sites.Perm sites') :
    chosen r (ordinary r ws z) sites k = chosen r (ordinary r ws' z) sites' k := by
  have eq (a : ℚ) : ordinary r ws a k = ordinary r ws' a k :=
    weighted_perm r _ hw a
  have applyDiff (l u : List ℚ) : chosen r (ordinary r l z) u k =
      mixed r (fun t => ordinary r l t k) u.reverse z := by
    simpa only [List.reverse_reverse] using chosen_ordinary r l u.reverse z k
  rw [applyDiff,applyDiff,show (fun t => ordinary r ws t k) =
    (fun t => ordinary r ws' t k) from funext eq]
  exact mixed_perm r _ ((List.reverse_perm sites).trans (hs.trans (List.reverse_perm sites').symm)) z

theorem ordinary_cons (r w : ℚ) (ws : List ℚ) (z : ℚ) (k : ℕ) :
    ordinary r (w :: ws) z k =
      ordinary r ws z k + incr r w (ordinary r ws z) k := by
  rw [incr_ordinary]
  simp only [ordinary,weighted]
  ring
end
noncomputable section
set_option autoImplicit false
open Finset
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
noncomputable section
set_option autoImplicit false
open Finset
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
noncomputable section
set_option autoImplicit false
open Finset
variable {X : Type}

/-- Selection by a common multiplier and individual upward rounding.
Here r is the ratio bound for sets with the cardinality of J and m is
the unselected moment. All powers are taken before rounding. -/
theorem selection (J : Finset X) (v a : X → ℚ) (cost N r h m D : ℚ)
    (hv : ∀ x ∈ J, 0 ≤ v x) (ha : ∀ x ∈ J, h * v x ≤ m * a x)
    (hn : 0 ≤ N) (hh : 0 ≤ h) (hm : 0 < m) (hd : 0 < D)
    (ratio : cost ≤ r * ∏ x ∈ J, v x)
    (scale : r * (D * m)^J.card ≤ N * h^J.card) :
    cost ≤ N * ∏ x ∈ J, (a x / D) := by
  have mul : h^J.card * ∏ x ∈ J, v x ≤ m^J.card * ∏ x ∈ J, a x := by
    simpa only [prod_mul_distrib,prod_const] using
      prod_le_prod (s := J) (f := fun x => h * v x) (g := fun x => m * a x)
        (fun x hx => mul_nonneg hh (hv x hx)) ha
  rw [prod_div_distrib,prod_const,← mul_div_assoc,le_div_iff₀ (pow_pos hd _)]
  apply le_of_mul_le_mul_right _ (pow_pos hm J.card)
  calc
    _ ≤ (r * ∏ x ∈ J, v x) * D^J.card * m^J.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ratio
        (pow_pos hd _).le) (pow_pos hm _).le
    _ = r * (D * m)^J.card * ∏ x ∈ J, v x := by rw [mul_pow]; ring
    _ ≤ N * h^J.card * ∏ x ∈ J, v x :=
      mul_le_mul_of_nonneg_right scale (prod_nonneg hv)
    _ = N * (h^J.card * ∏ x ∈ J, v x) := mul_assoc _ _ _
    _ ≤ N * (m^J.card * ∏ x ∈ J, a x) := mul_le_mul_of_nonneg_left mul hn
    _ = _ := by ring
end
noncomputable section
set_option autoImplicit false
open Finset
variable {X : Type} [DecidableEq X]

/-- Selection cost before dividing by the common denominator.
The singleton alternatives are disjoint from the short-marker power. -/
def selected (big : Finset X) (N Y : ℚ) (V : Finset X → ℚ) (J : Finset X) : ℚ :=
  if J = ∅ then N else if Disjoint J big then V J else if J.card = 1 then Y else 0

theorem selection_all (big : Finset X) (N Y D h m : ℚ) (d : ℕ)
    (a v : X → ℚ) (V : Finset X → ℚ) (R : ℕ → ℚ)
    (hn : 0 ≤ N) (hd : 0 < D) (hh : 0 ≤ h) (hm : 0 < m)
    (ha : ∀ x, 0 ≤ a x)
    (single : ∀ x ∈ big, Y * D ≤ N * a x)
    (hv : ∀ x ∉ big, 0 ≤ v x)
    (rounded : ∀ x ∉ big, h * v x ≤ m * a x)
    (scale : ∀ k, 1 ≤ k → k ≤ d → R k * (D*m)^k ≤ N * h^k)
    (ratio : ∀ J : Finset X, J.Nonempty → Disjoint J big → J.card ≤ d →
      V J ≤ R J.card * ∏ x ∈ J, v x)
    (zero : ∀ J : Finset X, Disjoint J big → d < J.card → V J = 0)
    (J : Finset X) : selected big N Y V J ≤ N * ∏ x ∈ J, (a x / D) := by
  have pos : 0 ≤ N * ∏ x ∈ J, (a x / D) :=
    mul_nonneg hn (prod_nonneg fun x _ => div_nonneg (ha x) hd.le)
  unfold selected
  split
  · subst J
    simp
  · rename_i ne
    have nonempty := nonempty_iff_ne_empty.mpr ne
    split
    · rename_i dis
      by_cases size : J.card ≤ d
      · exact selection J v a (V J) N (R J.card) h m D
          (fun x hx => hv x (disjoint_left.mp dis hx))
          (fun x hx => rounded x (disjoint_left.mp dis hx))
          hn hh hm hd (ratio J nonempty dis size) (scale _ (card_pos.mpr nonempty) size)
      · rw [zero J dis (by omega)]
        exact pos
    · rename_i overlap
      split
      · rename_i one
        obtain ⟨x,rfl⟩ := card_eq_one.mp one
        have mem : x ∈ big := by simpa using overlap
        rw [prod_singleton,← mul_div_assoc,le_div_iff₀ hd]
        exact single x mem
      · exact pos
end
noncomputable section
set_option autoImplicit false
open Finset
variable {X : Type} [DecidableEq X]

/-- Distinct short sites can carry equal weights. The designated list is a
list of sites with multiplicity of weights preserved. -/
structure Markers (X : Type) [DecidableEq X] where
  big : Finset X
  small : Finset X
  weight : X → ℚ
  full : ∀ x, x ∉ big → x ∈ small

def Markers.V (s : Markers X) (r : ℚ) (d : ℕ) (J : Finset X) :=
  chosen r (ordinary r (((s.small \ J).toList).map s.weight) 0)
    (J.toList.map s.weight) d

theorem oversized (s : Markers X) (r : ℚ) (d : ℕ) (J : Finset X) (large : d < J.card) :
    s.V r d J = 0 :=
  chosen_zero _ _ _ _ (by simpa using large)

def Markers.Y (r c : ℚ) (d : ℕ) := r * 2048^(d-1) * c^d

def Markers.N (s : Markers X) (r c : ℚ) (d : ℕ) := 5 * Markers.Y r c d + s.V r d ∅

def Markers.price (s : Markers X) (r c : ℚ) (d : ℕ) (J : Finset X) :=
  selected s.big (s.N r c d) (Markers.Y r c d) (s.V r d) J / (2048*c)^d

/-- Only the ratio table and the rounded integer inequalities are needed
for an active short-marker polynomial. -/
theorem active_price (s : Markers X) (r c D h : ℚ) (d : ℕ)
    (a : X → ℚ) (R : ℕ → ℚ) (hc : 0 < c) (hd : 0 < D) (hh : 0 ≤ h)
    (hn : 0 ≤ s.N r c d) (hm : 0 < s.V r d ∅)
    (ha : ∀ x, 0 ≤ a x)
    (single : ∀ x ∈ s.big, Markers.Y r c d * D ≤ s.N r c d * a x)
    (hv : ∀ x ∈ s.small, 0 ≤ s.V r d {x})
    (rounded : ∀ x ∈ s.small, h * s.V r d {x} ≤ s.V r d ∅ * a x)
    (scale : ∀ k, 1 ≤ k → k ≤ d → R k * (D*s.V r d ∅)^k ≤ s.N r c d * h^k)
    (ratio : ∀ J : Finset X, J.Nonempty → J ⊆ s.small → J.card ≤ d →
      s.V r d J ≤ R J.card * ∏ x ∈ J, s.V r d {x})
    (J : Finset X) :
    s.price r c d J ≤ s.N r c d / (2048*c)^d * ∏ x ∈ J, (a x / D) := by
  unfold Markers.price
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (mul_nonneg (by decide) hc.le) _)
  refine selection_all s.big _ _ D h (s.V r d ∅) d a (fun x => s.V r d {x}) (s.V r d) R
    hn hd hh hm ha single (fun x hx => hv x (s.full x hx))
    (fun x hx => rounded x (s.full x hx)) scale ?_ (fun T _ => oversized s r d T) J
  exact fun T ne dis => ratio T ne (fun x hx => s.full x (disjoint_left.mp dis hx))
end
noncomputable section
set_option autoImplicit false
open Finset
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
noncomputable section
set_option autoImplicit false
open Finset
variable {X : Type} [DecidableEq X]

theorem full_moment (ws : List ℚ) (z : ℚ) (k : ℕ) :
    ordinary 2048 ws z k = (z + 2048 * ws.sum)^k := by
  induction ws generalizing z with
  | nil => simp [ordinary,weighted]
  | cons w ws ih =>
    change (1-(2048:ℚ)/2048) * ordinary 2048 ws z k +
      (2048:ℚ)/2048 * ordinary 2048 ws (z+2048*w) k = _
    rw [ih,ih,List.sum_cons]
    norm_num
    rw [mul_add,add_assoc]

theorem full_power (S : Finset X) (w : X → ℚ) (k : ℕ) :
    ∑ U ∈ S.powerset, exactTerm w 2048 U k = (2048 * ∑ x ∈ S, w x)^k := by
  have h : (S.toList.map w).sum = ∑ x ∈ S, w x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x S hx ih =>
      rw [((toList_insert hx).map w).sum_eq,List.map_cons,List.sum_cons,ih,sum_insert hx]
  rw [exact_sum,full_moment,zero_add,h]

theorem short_events (S T : Finset X) (w : X → ℚ) (k : ℕ) :
    ∑ U ∈ T.powerset, shortCoeff S w k U = (2048 * ∑ x ∈ T ∩ S, w x)^k := by
  rw [← full_power]
  have cut : T.powerset.filter (fun U => U ⊆ S) = (T ∩ S).powerset := by
    ext U
    simp [subset_inter_iff]
  unfold shortCoeff
  rw [← sum_filter,cut]
variable {X : Type} [DecidableEq X] [Fintype X]

theorem large_events (B T : Finset X) :
    ∑ U ∈ T.powerset, largeCoeff B U = ((B ∩ T).card : ℚ) := by
  unfold largeCoeff
  rw [sum_comm]
  have cut : B ∩ T = B.filter (fun x => x ∈ T) := by ext; simp
  rw [cut,← sum_boole]
  exact sum_congr rfl fun x _ => by simp

theorem Markers.cover (s : Markers X) (c : ℚ) (d : ℕ) (T : Finset X)
    (hc : 0 < c) (hw : ∀ x, 0 ≤ s.weight x)
    (event : (s.big ∩ T).Nonempty ∨ c ≤ ∑ x ∈ T ∩ s.small, s.weight x) :
    1 ≤ ∑ U ∈ T.powerset, s.coeff c d U := by
  unfold coeff
  rw [sum_add_distrib,large_events,← sum_div,short_events]
  rcases event with hit | high
  · have many : 1 ≤ (s.big ∩ T).card := card_pos.mpr hit
    have pos : 0 ≤ ∑ x ∈ T ∩ s.small, s.weight x := sum_nonneg fun x _ => hw x
    exact le_add_of_le_of_nonneg (by exact_mod_cast many) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left high (by norm_num)) _
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
