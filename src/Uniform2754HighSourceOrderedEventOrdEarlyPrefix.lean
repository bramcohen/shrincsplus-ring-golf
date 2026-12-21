import Uniform2754HighSourceOrderedEventOrdEarlyActivity

/-! Before the first possible mark the cost of a used prefix is at
most one. When parents have disjoint children, delete the prefix
and allow independent starts on the cut. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
open Finset RunChain ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {R D : ℕ → Slice} {E : Field} {A : Finset Pin} {N : ℕ}

def launch (R : ℕ → Slice) (E : Field) (A : Finset Pin) (N t : ℕ) (x : Site) :=
  ∏ c ∈ kids {x}, (1 + live R E A (N-(t+1)) t x c)

theorem live_nn (he : ∀ t x, 0 ≤ E t x) (m t : ℕ) (x c : Site) :
    0 ≤ live R E A m t x c := by
  induction m generalizing t x c with
  | zero => exact le_rfl
  | succ m ih =>
    rw [live]
    split
    · exact le_rfl
    refine mul_nonneg (C_nonneg (he _ _)) ?_
    split
    · split
      · exact mul_nonneg (X_nonneg _)
          (mul_nonneg (add_nonneg zero_le_one (ih _ _ _)) (add_nonneg zero_le_one (ih _ _ _)))
      · exact le_rfl
    · exact add_nonneg (add_nonneg (ih _ _ _) (ih _ _ _)) (mul_nonneg (ih _ _ _) (ih _ _ _))

theorem launch_one (he : ∀ t x, 0 ≤ E t x) (t : ℕ) (x : Site) :
    1 ≤ launch R E A N t x := by
  unfold launch
  rw [two_kids, prod_pair (distinct x)]
  exact one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (live_nn he _ _ _ _))
    (le_add_of_nonneg_right (live_nn he _ _ _ _))

theorem drop_edge (he : ∀ t x, 0 ≤ E t x) (hup : ∀ t x, E t x ≤ 1)
    (t : ℕ) (x c : Site) (hp : (t+1,c) ∉ A) :
    1 + live R E A (N-(t+1)) t x c ≤ launch R E A N (t+1) c := by
  cases hm : N-(t+1) with
  | zero => simpa [live] using (launch_one (R:=R) (A:=A) (N:=N) he (t+1) c)
  | succ m =>
    rw [live]
    split
    · simpa using (launch_one (R:=R) (A:=A) (N:=N) he (t+1) c)
    have hc : (C (E t c) : PinFlow Pin) ≤ 1 := by
      apply le_def.mpr
      intro U
      simp only [C_coeff, one_coeff]
      split <;> [exact hup _ _; exact le_rfl]
    have hn (y : Site) := live_nn (R:=R) (A:=A) he m (t+1) c y
    simp only [launch, two_kids, prod_pair (distinct c),
      show N-(t+1+1) = m by omega]
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
      (add_nonneg (add_nonneg (hn _) (hn _)) (mul_nonneg (hn _) (hn _))))) ?_
    exact le_of_eq (by ring)

theorem expand_layer (he : ∀ t x, 0 ≤ E t x) (hup : ∀ t x, E t x ≤ 1)
    (t : ℕ) (hp : ∀ c, (t+1,c) ∉ A)
    (hd : (↑(D t) : Set Site).PairwiseDisjoint fun x => kids {x})
    (hs : (D t).biUnion (fun x => kids {x}) ⊆ D (t+1) \ R (t+1)) :
    (∏ x ∈ D t, launch R E A N t x) ≤
      ∏ y ∈ D (t+1) \ R (t+1), launch R E A N (t+1) y := by
  let B := (D t).biUnion (fun x => kids {x})
  calc
    _ ≤ ∏ y ∈ B, launch R E A N (t+1) y := by
      unfold B
      rw [prod_biUnion hd]
      refine prod_le_prod (fun x _ => zero_le_one.trans (launch_one he t x)) fun x _ => ?_
      exact prod_le_prod (fun c _ => add_nonneg zero_le_one (live_nn he _ _ _ _))
        fun c _ => drop_edge he hup t x c (hp c)
    _ ≤ _ := by
      rw [← prod_sdiff hs]
      have h := prod_le_prod (s := (D (t+1) \ R (t+1)) \ B)
        (f := fun _ => (1 : PinFlow Pin)) (g := launch R E A N (t+1))
        (fun _ _ => zero_le_one) (fun y _ => launch_one he _ y)
      rw [prod_const_one] at h
      exact le_mul_of_one_le_left (prod_nonneg fun y _ => zero_le_one.trans (launch_one he _ y)) h

theorem prefix_bound (he : ∀ t x, 0 ≤ E t x) (hup : ∀ t x, E t x ≤ 1)
    (k : ℕ) (hp : ∀ t < k, ∀ c, (t+1,c) ∉ A)
    (hr : ∀ t ≤ k, R t ⊆ D t)
    (hd : ∀ t < k, (↑(D t) : Set Site).PairwiseDisjoint fun x => kids {x})
    (hs : ∀ t < k, (D t).biUnion (fun x => kids {x}) ⊆ D (t+1) \ R (t+1)) :
    (∏ t ∈ range (k+1), ∏ x ∈ R t, launch R E A N t x) ≤
      ∏ x ∈ D k, launch R E A N k x := by
  induction k with
  | zero =>
    rw [prod_range_succ, prod_range_zero, one_mul, ← prod_sdiff (hr 0 le_rfl)]
    have h := prod_le_prod (s := D 0 \ R 0) (f := fun _ => (1 : PinFlow Pin))
      (g := launch R E A N 0) (fun _ _ => zero_le_one) (fun y _ => launch_one he _ y)
    rw [prod_const_one] at h
    exact le_mul_of_one_le_left (prod_nonneg fun y _ => zero_le_one.trans (launch_one he _ y)) h
  | succ k ih =>
    rw [prod_range_succ, ← prod_sdiff (hr (k+1) le_rfl)]
    refine mul_le_mul_of_nonneg_right ?_
      (prod_nonneg fun y _ => zero_le_one.trans (launch_one he _ y))
    exact (ih (fun t ht => hp t (by omega)) (fun t ht => hr t (by omega))
      (fun t ht => hd t (by omega)) (fun t ht => hs t (by omega))).trans
        (expand_layer he hup k (hp k (by omega)) (hd k (by omega)) (hs k (by omega)))

#print axioms prefix_bound
def start (R : ℕ → Slice) (E : Field) (A : Finset Pin) (N k : ℕ) (y : Site) :=
  1 + live R E A (N-(k+1)) k y y

theorem start_eq (k : ℕ) (x y : Site) (h : (k+1,y) ∉ A) :
    1 + live R E A (N-(k+1)) k x y = start R E A N k y := by
  unfold start
  cases N-(k+1) with
  | zero => rfl
  | succ m => simp [live,h]

theorem start_bound (he : ∀ t x, 0 ≤ E t x) (k : ℕ) (hp : ∀ y, (k+1,y) ∉ A)
    (hd : (↑(D k) : Set Site).PairwiseDisjoint fun x => kids {x})
    (S : Slice) (hs : (D k).biUnion (fun x => kids {x}) ⊆ S) :
    (∏ x ∈ D k, launch R E A N k x) ≤ ∏ y ∈ S, start R E A N k y := by
  let B := (D k).biUnion (fun x => kids {x})
  have hn (y : Site) : 1 ≤ start R E A N k y := le_add_of_nonneg_right (live_nn he _ _ _ _)
  calc
    _ = ∏ y ∈ B, start R E A N k y := by
      unfold B
      rw [prod_biUnion hd]
      refine prod_congr rfl fun x _ => prod_congr rfl fun y _ => ?_
      exact start_eq k x y (hp y)
    _ ≤ _ := by
      rw [← prod_sdiff hs]
      have h := prod_le_prod (s := S \ B) (f := fun _ => (1 : PinFlow Pin))
        (g := start R E A N k) (fun _ _ => zero_le_one) (fun y _ => hn y)
      rw [prod_const_one] at h
      exact le_mul_of_one_le_left (prod_nonneg fun y _ => zero_le_one.trans (hn y)) h

theorem cut_bound (he : ∀ t x, 0 ≤ E t x) (hup : ∀ t x, E t x ≤ 1)
    (k m : ℕ) (hp : ∀ t ≤ k, ∀ c, (t+1,c) ∉ A)
    (hr : ∀ t ≤ k, R t ⊆ D t)
    (hd : ∀ t ≤ k, (↑(D t) : Set Site).PairwiseDisjoint fun x => kids {x})
    (hs : ∀ t < k, (D t).biUnion (fun x => kids {x}) ⊆ D (t+1) \ R (t+1))
    (S : Slice) (hc : (D k).biUnion (fun x => kids {x}) ⊆ S) :
    relaxed R E (k+1+m) A ≤
      ((∏ y ∈ S, start R E A (k+1+m) k y) *
       ∏ j ∈ range m, ∏ x ∈ R (k+1+j), launch R E A (k+1+m) (k+1+j) x).coeff A := by
  rw [relaxed_live, prod_range_add]
  apply le_def.mp _ A
  refine mul_le_mul_of_nonneg_right ?_ ?_
  · exact (prefix_bound he hup k (fun t ht => hp t ht.le) hr
      (fun t ht => hd t ht.le) hs).trans (start_bound he k (hp k le_rfl) (hd k le_rfl) S hc)
  · exact prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
      zero_le_one.trans (launch_one he _ _)

#print axioms cut_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early
