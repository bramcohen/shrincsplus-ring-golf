import Uniform2754HighSourceOrderedEventOrdRec
/-!
The normal form of the recursive potentials (clyde-highdeep).  No `sorry`.  Additive.
Imports `...OrdRec`.  Requires the base `Srec 0 ∅ t x = 0` off the roots.

* `Spot N t x := Sfix ∅ N ∅ t x` and `Kpot N t x := ∏ c ∈ kids {x}, (1 + pp t * Spot N (t + 1) c)`.
  Lemma A, `Srec_empty_indep` / `Sfix_empty_eq`: the empty-label potential does not depend on the
  pin set `P`.
* Lemma B, `Srec_empty_le` / `Spot_le` / `Kpot_le`: under the node conditions of `GCs_le` for `Sg`
  (`hS0`, `hHit`, `hEv`, `hGen`), `Srec P m ∅ t x ≤ Sg t x` for all `m t x`, hence
  `Kpot N t x ≤ ∏ c ∈ kids {x}, (1 + pp t * Sg (t + 1) c)`.
* Lemma C, `Rcrec_empty_le_Cg`: with `hGam`, `Rcrec P N n t ∅ ≤ Cg Γ n t` (all `n t`).
* Lemma D, `kidFac_factor` / `Rcrec_step_factor`: with the edge ratio
  `v P N A t c := pp t * Sfix P N A (t + 1) c / (1 + pp t * Spot N (t + 1) c)`,
  `kidFac (Sfix P N) t x g = Kpot N t x * ∏ c ∈ (kids {x}).filter (g c ≠ ∅), v P N (g c) t c`, and
  `Rcrec P N (n + 1) t B = (∏ x ∈ roots t, Kpot N t x) * ∑ B0, ∑ g, (∏ x ∈ roots t,
  ∏ c ∈ (kids {x}).filter (g c ≠ ∅), v P N (g c) t c) * Rcrec P N n (t + 1) (B \ B0)`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-! ### The constant-empty splitting -/

theorem kidFac_of_empty {q : ℚ} {r F : ℕ → ℚ} (S : Finset Pin → ℕ → Site → ℚ) (t : ℕ) (x : Site)
    {g : Site → Finset Pin} (hg : ∀ c, g c = ∅) :
    kidFac q r F S t x g = ∏ c ∈ kids {x}, (1 + pp q r F t * S ∅ (t + 1) c) := by
  unfold kidFac
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [if_pos (hg c)]

theorem mem_piFinset_empty_powerset {ι : Type} [DecidableEq ι] [Fintype ι] {A : Finset Pin}
    (hA : A = ∅) {g : ι → Finset Pin}
    (hg : g ∈ Fintype.piFinset fun _ : ι => A.powerset) : g = fun _ => ∅ := by
  funext c
  have h := Fintype.mem_piFinset.mp hg c
  rw [Finset.mem_powerset, hA] at h
  exact Finset.subset_empty.mp h

/-- A sum over the splittings of the empty pin set has the single term `g = fun _ => ∅`. -/
theorem sum_splits_empty {ι : Type} [DecidableEq ι] [Fintype ι] {A : Finset Pin} (hA : A = ∅)
    {p : (ι → Finset Pin) → Prop} (hp : p fun _ => ∅) (f : (ι → Finset Pin) → ℚ) :
    ∑ g ∈ (Fintype.piFinset fun _ : ι => A.powerset).filter p, f g = f fun _ => ∅ := by
  rw [Finset.sum_eq_single (fun _ => ∅)]
  · intro g hg hne
    rw [Finset.mem_filter] at hg
    exact absurd (mem_piFinset_empty_powerset hA hg.1) hne
  · intro h
    refine absurd (Finset.mem_filter.mpr ⟨?_, hp⟩) h
    exact Fintype.mem_piFinset.mpr fun _ => Finset.mem_powerset.mpr (Finset.empty_subset _)

theorem splits_const_empty (x : Site) : Splits x ∅ fun _ => ∅ :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => Finset.disjoint_empty_left _,
    Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
      rw [Finset.mem_biUnion] at hy
      obtain ⟨_, _, h⟩ := hy
      exact Finset.notMem_empty _ h⟩

theorem splitsR_const_empty (R : Finset Site) : SplitsR R ∅ fun _ => ∅ :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => Finset.disjoint_empty_left _,
    Finset.eq_empty_iff_forall_notMem.mpr fun y hy => by
      rw [Finset.mem_biUnion] at hy
      obtain ⟨_, _, h⟩ := hy
      exact Finset.notMem_empty _ h⟩

/-! ### Lemma A: the empty-label potential does not depend on the pin set -/

theorem Srec_empty_indep {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (P P' : Finset Pin) :
    ∀ (m t : ℕ) (x : Site), Srec q r F roots a b P m ∅ t x = Srec q r F roots a b P' m ∅ t x := by
  intro m
  induction m with
  | zero => intro t x; simp only [Srec]
  | succ m ih =>
    intro t x
    have hK : ∀ y, ∏ c ∈ kids {y}, (1 + pp q r F t * Srec q r F roots a b P m ∅ (t + 1) c) =
        ∏ c ∈ kids {y}, (1 + pp q r F t * Srec q r F roots a b P' m ∅ (t + 1) c) :=
      fun y => Finset.prod_congr rfl fun c _ => by rw [ih]
    simp only [Srec, Finset.notMem_empty, if_false, if_true]
    by_cases h1 : x ∈ roots t
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h3 : rootPartner (roots t) x
      · rw [if_pos h3, if_pos h3, sum_splits_empty rfl (splits_const_empty x),
          sum_splits_empty rfl (splits_const_empty x),
          kidFac_of_empty _ _ _ (fun _ => rfl), kidFac_of_empty _ _ _ (fun _ => rfl), hK]
      · rw [if_neg h3, if_neg h3, hK]

/-- The empty-label potential, with the canonical pin set `∅`. -/
def Spot (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N t : ℕ) (x : Site) : ℚ :=
  Sfix q r F roots a b ∅ N ∅ t x

theorem Sfix_empty_eq {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (a b : ℕ → ℚ)
    (P : Finset Pin) (N t : ℕ) (x : Site) :
    Sfix q r F roots a b P N ∅ t x = Spot q r F roots a b N t x :=
  Srec_empty_indep roots a b P ∅ _ t x

/-- The kid product of the empty-label potential. -/
def Kpot (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N t : ℕ) (x : Site) : ℚ :=
  ∏ c ∈ kids {x}, (1 + pp q r F t * Spot q r F roots a b N (t + 1) c)

theorem Spot_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N t : ℕ) (x : Site) :
    0 ≤ Spot q r F roots a b N t x :=
  Sfix_nonneg hr roots ha hb ∅ N ∅ t x

theorem one_le_Kpot {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (N t : ℕ) (x : Site) :
    1 ≤ Kpot q r F roots a b N t x := by
  unfold Kpot
  calc (1 : ℚ) = ∏ _c ∈ kids {x}, (1 : ℚ) := by rw [Finset.prod_const_one]
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun c _ => ?_
      have := mul_nonneg (hr.hpp t) (Spot_nonneg hr roots ha hb N (t + 1) c)
      linarith

/-! ### Lemma B: the recursive potential is the least solution -/

section Least
variable {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) {a b : ℕ → ℚ}
  (Sg : ℕ → Site → ℚ)
  (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
  (hS0 : ∀ t x, 0 ≤ Sg t x)
  (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ Sg t x)
  (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
    (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Sg t x)
  (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
    (∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c)) - 1 ≤ Sg t x)

include hr ha hb hS0 hHit hEv hGen in
theorem Srec_empty_le (P : Finset Pin) :
    ∀ (m t : ℕ) (x : Site), Srec q r F roots a b P m ∅ t x ≤ Sg t x := by
  intro m
  induction m with
  | zero =>
    intro t x
    simp only [Srec, if_true]
    by_cases hx : x ∈ roots t
    · rw [if_pos hx]; exact hHit t x hx
    · rw [if_neg hx]; exact hS0 t x
  | succ m ih =>
    intro t x
    have hK : ∏ c ∈ kids {x}, (1 + pp q r F t * Srec q r F roots a b P m ∅ (t + 1) c) ≤
        ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) := by
      refine Finset.prod_le_prod (fun c _ => ?_) fun c _ => ?_
      · have := mul_nonneg (hr.hpp t) (Srec_nonneg hr roots ha hb P m ∅ (t + 1) c)
        linarith
      · have := mul_le_mul_of_nonneg_left (ih (t + 1) c) (hr.hpp t)
        linarith
    simp only [Srec, Finset.notMem_empty, if_false, if_true]
    by_cases h1 : x ∈ roots t
    · rw [if_pos h1]; exact hHit t x h1
    · rw [if_neg h1]
      by_cases h3 : rootPartner (roots t) x
      · rw [if_pos h3, sum_splits_empty rfl (splits_const_empty x),
          kidFac_of_empty _ _ _ (fun _ => rfl)]
        exact le_trans (mul_le_mul_of_nonneg_left hK (by linarith [hb t])) (hEv t x h1 h3)
      · rw [if_neg h3]
        refine le_trans ?_ (hGen t x h1 h3)
        linarith

include hr ha hb hS0 hHit hEv hGen in
theorem Spot_le (N t : ℕ) (x : Site) : Spot q r F roots a b N t x ≤ Sg t x :=
  Srec_empty_le hr roots Sg ha hb hS0 hHit hEv hGen ∅ _ t x

include hr ha hb hS0 hHit hEv hGen in
theorem Kpot_le (N t : ℕ) (x : Site) :
    Kpot q r F roots a b N t x ≤ ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) := by
  unfold Kpot
  refine Finset.prod_le_prod (fun c _ => ?_) fun c _ => ?_
  · have := mul_nonneg (hr.hpp t) (Spot_nonneg hr roots ha hb N (t + 1) c)
    linarith
  · have := mul_le_mul_of_nonneg_left (Spot_le hr roots Sg ha hb hS0 hHit hEv hGen N (t + 1) c)
      (hr.hpp t)
    linarith

/-! ### Lemma C: the empty root charge is at most the special product -/

theorem Cg_nonneg {Γ : ℕ → ℚ} (hΓ1 : ∀ t, 1 ≤ Γ t) : ∀ n t, 0 ≤ Cg Γ n t := by
  intro n
  induction n with
  | zero => intro t; simp only [Cg]; norm_num
  | succ n ih => intro t; simp only [Cg]; exact mul_nonneg (by linarith [hΓ1 t]) (ih (t + 1))

include hr ha hb hS0 hHit hEv hGen in
theorem Rcrec_empty_le_Cg (Γ : ℕ → ℚ) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * Sg (t + 1) c) ≤ Γ t)
    (P : Finset Pin) (N : ℕ) :
    ∀ (n t : ℕ), Rcrec q r F roots a b P N n t ∅ ≤ Cg Γ n t := by
  intro n
  induction n with
  | zero =>
    intro t
    simp only [Rcrec, Cg, if_true]
    exact le_rfl
  | succ n ih =>
    intro t
    simp only [Rcrec, Cg]
    rw [Finset.powerset_empty, Finset.sum_singleton,
      sum_splits_empty rfl (splitsR_const_empty (roots t)), Finset.sdiff_empty]
    refine mul_le_mul ?_ (ih (t + 1)) (Rcrec_nonneg hr roots ha hb P N n (t + 1) ∅)
      (by linarith [hΓ1 t])
    refine le_trans ?_ (hGam t)
    refine Finset.prod_le_prod (fun x _ => kidFac_nonneg hr (Sfix_nonneg hr roots ha hb P N) t x _)
      fun x _ => ?_
    rw [kidFac_of_empty _ _ _ (fun _ => rfl)]
    refine Finset.prod_le_prod (fun c _ => ?_) fun c _ => ?_
    · have := mul_nonneg (hr.hpp t) (Sfix_nonneg hr roots ha hb P N ∅ (t + 1) c)
      linarith
    · have hle : Sfix q r F roots a b P N ∅ (t + 1) c ≤ Sg (t + 1) c :=
        Srec_empty_le hr roots Sg ha hb hS0 hHit hEv hGen P (N - (t + 1)) (t + 1) c
      have := mul_le_mul_of_nonneg_left hle (hr.hpp t)
      linarith

end Least

/-! ### Lemma D: the factorised kid factor and root step -/

/-- The edge ratio of a labelled kid `c` (date `t + 1`) carrying the label `A`. -/
def v (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (P : Finset Pin) (N : ℕ)
    (A : Finset Pin) (t : ℕ) (c : Site) : ℚ :=
  pp q r F t * Sfix q r F roots a b P N A (t + 1) c /
    (1 + pp q r F t * Spot q r F roots a b N (t + 1) c)

theorem kidFac_factor {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N t : ℕ) (x : Site)
    (g : Site → Finset Pin) :
    kidFac q r F (Sfix q r F roots a b P N) t x g =
      Kpot q r F roots a b N t x *
        ∏ c ∈ (kids {x}).filter (fun c => g c ≠ ∅), v q r F roots a b P N (g c) t c := by
  unfold kidFac Kpot
  rw [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  have hpos : 0 < 1 + pp q r F t * Spot q r F roots a b N (t + 1) c := by
    have := mul_nonneg (hr.hpp t) (Spot_nonneg hr roots ha hb N (t + 1) c)
    linarith
  by_cases h : g c = ∅
  · rw [if_pos h, if_neg (not_not.mpr h), mul_one, Sfix_empty_eq]
  · rw [if_neg h, if_pos h]
    unfold v
    have hne := hpos.ne'
    field_simp

theorem Rcrec_step_factor {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (P : Finset Pin) (N n t : ℕ)
    (B : Finset Pin) :
    Rcrec q r F roots a b P N (n + 1) t B =
      (∏ x ∈ roots t, Kpot q r F roots a b N t x) *
        ∑ B0 ∈ B.powerset,
          ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
            (∏ x ∈ roots t,
                ∏ c ∈ (kids {x}).filter (fun c => g c ≠ ∅), v q r F roots a b P N (g c) t c) *
              Rcrec q r F roots a b P N n (t + 1) (B \ B0) := by
  have hstep : Rcrec q r F roots a b P N (n + 1) t B =
      ∑ B0 ∈ B.powerset,
        ∑ g ∈ (Fintype.piFinset fun _ : Site => B0.powerset).filter (SplitsR (roots t) B0),
          (∏ x ∈ roots t, kidFac q r F (Sfix q r F roots a b P N) t x g) *
            Rcrec q r F roots a b P N n (t + 1) (B \ B0) := by
    simp only [Rcrec]
  refine hstep.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B0 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg (· * Rcrec q r F roots a b P N n (t + 1) (B \ B0))
    (Finset.prod_congr rfl fun x _ => kidFac_factor hr roots ha hb P N t x g)

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
