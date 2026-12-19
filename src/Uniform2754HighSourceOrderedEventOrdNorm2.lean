import Uniform2754HighSourceOrderedEventOrdRec2
import Uniform2754HighSourceOrderedEventOrdNorm
/-!
Normal-form facts for the restricted potentials `Srec2` / `Rcrec2` (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.
Additive, new names.  Imports `OrdRec2` (danieljperry-c1, 1fdb50cd) and `OrdNorm`.

* `Srec2_eq_Srec_empty`, `Sfix2_eq_Spot`, `Rcrec2_empty_eq` : with the EMPTY pin family `P = ∅` and empty labels, the restricted
  potentials are the unrestricted ones (the rule R1 and the rule R2 never fire).
* `Srec2_empty_le`, `Rcrec2_empty_le_Cg` : for every pin family `P`, the empty-label potential `Srec2 P m ∅ t x` is at most `Sg t x`
  under the node conditions of `GCs_le`, hence `Rcrec2 P N n t ∅ ≤ Cg Γ n t` (so Clyde's Cg bound holds for the restricted charge).
* `Kpot2`, `v2`, `kidFac2_factor`, `Rcrec2_step_factor` : the factorised kid factor and root step with the P-dependent empty
  potential `Sfix2 P N ∅` in place of `Spot` (with R1 the empty-label potential at a pinned site is `0`, so `Kpot2 ≤ Kpot` and the
  factorisation is with `Kpot2 P`, not `Kpot`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem kidFac2_of_empty {q : ℚ} {r F : ℕ → ℚ} (R : Finset Site) (P : Finset Pin)
    (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site)
    {g : Site → Finset Pin} (hg : ∀ c, g c = ∅) :
    kidFac2 q r F R P S t x g = ∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c) := by
  unfold kidFac2
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [if_pos (hg c)]

/-! ### Empty pin family: the restricted potentials are the unrestricted ones -/

theorem Srec2_eq_Srec_empty {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ∀ (m t : ℕ) (x : Site),
      Srec2 q r F roots a b ∅ m ∅ t x = Srec q r F roots a b ∅ m ∅ t x := by
  intro m
  induction m with
  | zero => intro t x; simp only [Srec2, Srec]
  | succ m ih =>
    intro t x
    have hK : ∀ y, ∏ c ∈ kids {y}, (1 + pp q r F t * Srec2 q r F roots a b ∅ m ∅ (t + 1) c) =
        ∏ c ∈ kids {y}, (1 + pp q r F t * Srec q r F roots a b ∅ m ∅ (t + 1) c) :=
      fun y => Finset.prod_congr rfl fun c _ => by rw [ih]
    simp only [Srec2, Srec, Finset.notMem_empty, if_false, if_true]
    by_cases h1 : x ∈ roots t
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h3 : rootPartner (roots t) x
      · rw [if_pos h3, if_pos h3, sum_splits_empty rfl (splits_const_empty x),
          sum_splits_empty rfl (splits_const_empty x),
          kidFac2_of_empty _ _ _ _ _ (fun _ => rfl), kidFac_of_empty _ _ _ (fun _ => rfl), hK]
      · rw [if_neg h3, if_neg h3, hK]

theorem Sfix2_eq_Spot {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N t : ℕ)
    (x : Site) :
    Sfix2 q r F roots a b ∅ N ∅ t x = Spot q r F roots a b N t x :=
  Srec2_eq_Srec_empty roots a b (N - t) t x

theorem Rcrec2_empty_eq {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) :
    ∀ (n t : ℕ), Rcrec2 q r F roots a b ∅ N n t ∅ = Rcrec q r F roots a b ∅ N n t ∅ := by
  intro n
  induction n with
  | zero => intro t; simp only [Rcrec2, Rcrec, if_true]
  | succ n ih =>
    intro t
    simp only [Rcrec2, Rcrec]
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty]
    rw [← Finset.powerset_empty]
    rw [sum_splits_empty rfl (splitsR_const_empty (roots t)),
      sum_splits_empty rfl (splitsR_const_empty (roots t)), ih (t + 1)]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [kidFac2_of_empty _ _ _ _ _ (fun _ => rfl), kidFac_of_empty _ _ _ (fun _ => rfl)]
    refine Finset.prod_congr rfl fun c _ => ?_
    have h := Srec2_eq_Srec_empty (q := q) (r := r) (F := F) roots a b (N - (t + 1)) (t + 1) c
    simp only [Sfix2, Sfix]
    rw [h]

/-! ### The empty-label potential of the restricted recursion is below any supersolution -/

theorem Srec2_empty_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hS0 : ∀ t x, 0 ≤ Sg t x)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (P : Finset Pin) :
    ∀ (m t : ℕ) (x : Site), Srec2 q r F roots a b P m ∅ t x ≤ Sg t x := by
  intro m
  induction m with
  | zero =>
    intro t x
    simp only [Srec2, if_true]
    by_cases hx : x ∈ roots t
    · rw [if_pos hx]; exact hHit t x hx
    · rw [if_neg hx]; exact hS0 t x
  | succ m ih =>
    intro t x
    have hK : ∏ c ∈ kids {x}, (1 + pp q r F t * Srec2 q r F roots a b P m ∅ (t + 1) c) ≤
        ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) := by
      refine Finset.prod_le_prod (fun c _ => ?_) fun c _ => ?_
      · have := mul_nonneg (hr.hpp t) (Srec2_nonneg hr roots ha hb P m ∅ (t + 1) c)
        linarith
      · have := mul_le_mul_of_nonneg_left (ih (t + 1) c) (hr.hpp t)
        linarith
    simp only [Srec2, Finset.notMem_empty, if_false, if_true]
    by_cases h1 : x ∈ roots t
    · rw [if_pos h1]; exact hHit t x h1
    · rw [if_neg h1]
      by_cases hP : (t, x) ∈ P
      · rw [if_pos hP]; exact hS0 t x
      · rw [if_neg hP]
        by_cases h3 : rootPartner (roots t) x
        · rw [if_pos h3, sum_splits_empty rfl (splits_const_empty x),
            kidFac2_of_empty _ _ _ _ _ (fun _ => rfl)]
          exact le_trans (mul_le_mul_of_nonneg_left hK (by linarith [hb t])) (hEv t x h1 h3)
        · rw [if_neg h3]
          refine le_trans ?_ (hGen t x h1 h3)
          linarith

theorem Rcrec2_empty_le_Cg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (Sg : ℕ → Site → ℚ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hS0 : ∀ t x, 0 ≤ Sg t x)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)
    (Γ : ℕ → ℚ) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (P : Finset Pin) (N : ℕ) :
    ∀ (n t : ℕ), Rcrec2 q r F roots a b P N n t ∅ ≤ Cg Γ n t := by
  intro n
  induction n with
  | zero =>
    intro t
    simp only [Rcrec2, Cg, if_true]
    exact le_rfl
  | succ n ih =>
    intro t
    simp only [Rcrec2, Cg]
    rw [Finset.powerset_empty, Finset.sum_singleton,
      sum_splits_empty rfl (splitsR_const_empty (roots t)), Finset.sdiff_empty]
    refine mul_le_mul ?_ (ih (t + 1)) (Rcrec2_nonneg hr roots ha hb P N n (t + 1) ∅)
      (by linarith [hΓ1 t])
    refine le_trans ?_ (hGam t)
    refine Finset.prod_le_prod
      (fun x _ => kidFac2_nonneg hr (roots t) P (Sfix2_nonneg hr roots ha hb P N) t x _)
      fun x _ => ?_
    rw [kidFac2_of_empty _ _ _ _ _ (fun _ => rfl)]
    refine Finset.prod_le_prod (fun c _ => ?_) fun c _ => ?_
    · have := mul_nonneg (hr.hpp t) (Sfix2_nonneg hr roots ha hb P N ∅ (t + 1) c)
      linarith
    · have hle : Sfix2 q r F roots a b P N ∅ (t + 1) c ≤ Sg (t + 1) c :=
        Srec2_empty_le hr roots Sg ha hb hS0 hHit hEv hGen P (N - (t + 1)) (t + 1) c
      have := mul_le_mul_of_nonneg_left hle (hr.hpp t)
      linarith

/-! ### The factorised kid factor and root step for the restricted recursion -/

/-- The kid product of the empty-label restricted potential (it depends on `P` through the rule R1). -/
def Kpot2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin) (N t : ℕ)
    (x : Site) : ℚ :=
  ∏ c ∈ kids {x}, (1 + pp q r F t * Sfix2 q r F roots a b P N ∅ (t + 1) c)

/-- The edge ratio of a labelled kid `c` (date `t + 1`) of `x` carrying the label `A`, with the canonical-parent rule. -/
def v2 (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin) (N : ℕ)
    (R : Finset Site) (A : Finset Pin) (t : ℕ) (x c : Site) : ℚ :=
  (if (t + 1, c) ∈ A ∧ ¬ canonLeg R P t x c then 0
    else pp q r F t * Sfix2 q r F roots a b P N A (t + 1) c) /
    (1 + pp q r F t * Sfix2 q r F roots a b P N ∅ (t + 1) c)

theorem kidFac2_factor {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N t : ℕ) (x : Site)
    (g : Site → Finset Pin) :
    kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g =
      Kpot2 q r F roots a b P N t x *
        ∏ c ∈ (kids {x}).filter (fun c => g c ≠ ∅),
          v2 q r F roots a b P N (roots t) (g c) t x c := by
  unfold kidFac2 Kpot2
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hpos : 0 < 1 + pp q r F t * Sfix2 q r F roots a b P N ∅ (t + 1) c := by
    have := mul_nonneg (hr.hpp t) (Sfix2_nonneg hr roots ha hb P N ∅ (t + 1) c)
    linarith
  by_cases h : g c = ∅
  · rw [if_pos h, if_neg (not_not.mpr h), mul_one]
  · rw [if_neg h, if_pos h]
    unfold v2
    by_cases hz : (t + 1, c) ∈ g c ∧ ¬ canonLeg (roots t) P t x c
    · simp [hz]
    · simp only [if_neg hz]
      have hne := hpos.ne'
      field_simp

theorem Rcrec2_step_factor {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N n t : ℕ)
    (B : Finset Pin) :
    Rcrec2 q r F roots a b P N (n + 1) t B =
      (∏ x ∈ roots t, Kpot2 q r F roots a b P N t x) *
        ∑ B0 ∈ B.powerset,
          ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
            (∏ x ∈ roots t,
                ∏ c ∈ (kids {x}).filter (fun c => g c ≠ ∅),
                  v2 q r F roots a b P N (roots t) (g c) t x c) *
              Rcrec2 q r F roots a b P N n (t + 1) (B \ B0) := by
  have hstep : Rcrec2 q r F roots a b P N (n + 1) t B =
      ∑ B0 ∈ B.powerset,
        ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
          (∏ x ∈ roots t, kidFac2 q r F (roots t) P (Sfix2 q r F roots a b P N) t x g) *
            Rcrec2 q r F roots a b P N n (t + 1) (B \ B0) := by
    simp only [Rcrec2]
  refine hstep.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (· * Rcrec2 q r F roots a b P N n (t + 1) (B \ B0))
    (Finset.prod_congr rfl fun x _ => kidFac2_factor hr roots ha hb P N t x g)

#print axioms Rcrec2_empty_eq
#print axioms Rcrec2_empty_le_Cg
#print axioms Rcrec2_step_factor
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
