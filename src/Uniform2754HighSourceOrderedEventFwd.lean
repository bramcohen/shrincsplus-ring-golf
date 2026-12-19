import Uniform2754HighSourceOrderedEventPairs
/-!
The forward recursions of the cover process (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `Estep s Y h` : one step of the process at date `s` from the open set `Y`; `ExY (k+1) t Y h = Estep t Y (ExY k (t+1) . h)` (by definition).
* `ExY_mono`, `ExY_add`, `ExY_cmul`, `ExY_const`, `ExY_sum` : `ExY` is monotone, linear, and constants are fixed (`piw` is a probability).
* `ExY_succ_last` : the tower property `ExY (k+1) t Y h = ExY k t Y (Estep (t+k) . h)` (one more step at the end).
* `u s c = E[c in Y_s]`, `v s c c' = E[c, c' in Y_s]` from the empty start, and the forward bounds
  `u_succ` : `u (s+1) c <= pp s * sum_x Tm c x * (u s x + [x in roots s])`,
  `v_succ` (for `c != c'`) : `v (s+1) c c' <= pp s ^ 2 * sum_(x,x') Tm c x * Tm c' x' * (v s x x' + u s x [x' in R] + [x in R] u s x' + [x in R][x' in R])`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The rates are usable: `w >= 0`, `F >= 0`, `kappa != 0`. -/
structure RatesOK (q : ℚ) (r F : ℕ → ℚ) : Prop where
  hw : ∀ t, 0 ≤ q * r t
  hF : ∀ t, 0 ≤ F t
  hκ : ∀ t, q * r t + F (t + 1) ≠ 0

theorem RatesOK.hκ0 {q : ℚ} {r F : ℕ → ℚ} (h : RatesOK q r F) (t : ℕ) :
    0 ≤ q * r t + F (t + 1) := add_nonneg (h.hw t) (h.hF _)

theorem RatesOK.hpp {q : ℚ} {r F : ℕ → ℚ} (h : RatesOK q r F) (t : ℕ) : 0 ≤ pp q r F t :=
  div_nonneg (h.hF _) (h.hκ0 t)

/-- One step of the process at date `s`. -/
def Estep (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (Y : Finset Site)
    (h : Finset Site → ℚ) : ℚ :=
  ∑ A ∈ (kids (Y ∪ roots s)).powerset,
    piw (q * r s) (F (s + 1)) (q * r s + F (s + 1)) (kids (Y ∪ roots s)) A *
      h (kids (Y ∪ roots s) \ A)

theorem ExY_succ_def (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (k t : ℕ)
    (Y : Finset Site) (h : Finset Site → ℚ) :
    ExY q r F roots (k + 1) t Y h =
      Estep q r F roots t Y (fun Y' => ExY q r F roots k (t + 1) Y' h) := rfl

theorem Estep_mono {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) (s : ℕ)
    (Y : Finset Site) {f g : Finset Site → ℚ} (hfg : ∀ Y', f Y' ≤ g Y') :
    Estep q r F roots s Y f ≤ Estep q r F roots s Y g :=
  Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hfg _)
    (piw_nonneg _ _ (hr.hw s) (hr.hF _) (hr.hκ0 s) _ _)

theorem Estep_add (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (Y : Finset Site)
    (f g : Finset Site → ℚ) :
    Estep q r F roots s Y (fun Y' => f Y' + g Y') =
      Estep q r F roots s Y f + Estep q r F roots s Y g := by
  unfold Estep
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun A _ => by ring

theorem Estep_cmul (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (Y : Finset Site)
    (a : ℚ) (f : Finset Site → ℚ) :
    Estep q r F roots s Y (fun Y' => a * f Y') = a * Estep q r F roots s Y f := by
  unfold Estep
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ => by ring

theorem Estep_const {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) (s : ℕ)
    (Y : Finset Site) (a : ℚ) :
    Estep q r F roots s Y (fun _ => a) = a := by
  unfold Estep
  rw [← Finset.sum_mul, piw_sum _ _ _ (hr.hκ s), one_mul]

theorem ExY_mono {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) :
    ∀ (k t : ℕ) (Y : Finset Site) {f g : Finset Site → ℚ}, (∀ Y', f Y' ≤ g Y') →
      ExY q r F roots k t Y f ≤ ExY q r F roots k t Y g := by
  intro k
  induction k with
  | zero => intro t Y f g hfg; exact hfg Y
  | succ k ih =>
    intro t Y f g hfg
    rw [ExY_succ_def, ExY_succ_def]
    exact Estep_mono hr roots t Y fun Y' => ih (t + 1) Y' hfg

theorem ExY_add (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) :
    ∀ (k t : ℕ) (Y : Finset Site) (f g : Finset Site → ℚ),
      ExY q r F roots k t Y (fun Y' => f Y' + g Y') =
        ExY q r F roots k t Y f + ExY q r F roots k t Y g := by
  intro k
  induction k with
  | zero => intro t Y f g; rfl
  | succ k ih =>
    intro t Y f g
    rw [ExY_succ_def, ExY_succ_def, ExY_succ_def,
      show (fun Y' => ExY q r F roots k (t + 1) Y' (fun Y'' => f Y'' + g Y'')) =
        (fun Y' => ExY q r F roots k (t + 1) Y' f + ExY q r F roots k (t + 1) Y' g) from
        funext fun Y' => ih (t + 1) Y' f g]
    exact Estep_add q r F roots t Y _ _

theorem ExY_cmul (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) :
    ∀ (k t : ℕ) (Y : Finset Site) (a : ℚ) (f : Finset Site → ℚ),
      ExY q r F roots k t Y (fun Y' => a * f Y') = a * ExY q r F roots k t Y f := by
  intro k
  induction k with
  | zero => intro t Y a f; rfl
  | succ k ih =>
    intro t Y a f
    rw [ExY_succ_def, ExY_succ_def,
      show (fun Y' => ExY q r F roots k (t + 1) Y' (fun Y'' => a * f Y'')) =
        (fun Y' => a * ExY q r F roots k (t + 1) Y' f) from
        funext fun Y' => ih (t + 1) Y' a f]
    exact Estep_cmul q r F roots t Y a _

theorem ExY_const {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) :
    ∀ (k t : ℕ) (Y : Finset Site) (a : ℚ), ExY q r F roots k t Y (fun _ => a) = a := by
  intro k
  induction k with
  | zero => intro t Y a; rfl
  | succ k ih =>
    intro t Y a
    rw [ExY_succ_def,
      show (fun Y' => ExY q r F roots k (t + 1) Y' (fun _ => a)) = (fun _ => a) from
        funext fun Y' => ih (t + 1) Y' a]
    exact Estep_const hr roots t Y a

theorem ExY_sum {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {ι : Type} [DecidableEq ι] (S : Finset ι) (k t : ℕ) (Y : Finset Site) (f : ι → Finset Site → ℚ) :
    ExY q r F roots k t Y (fun Y' => ∑ i ∈ S, f i Y') = ∑ i ∈ S, ExY q r F roots k t Y (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using ExY_const hr roots k t Y 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [ExY_add, ih]

theorem ExY_succ_last (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) :
    ∀ (k t : ℕ) (Y : Finset Site) (h : Finset Site → ℚ) (s : ℕ), s = t + k →
      ExY q r F roots (k + 1) t Y h =
        ExY q r F roots k t Y (fun Y' => Estep q r F roots s Y' h) := by
  intro k
  induction k with
  | zero =>
    intro t Y h s hs
    have : s = t := by omega
    subst this
    rfl
  | succ k ih =>
    intro t Y h s hs
    rw [ExY_succ_def, ExY_succ_def,
      show (fun Y' => ExY q r F roots (k + 1) (t + 1) Y' h) =
        (fun Y' => ExY q r F roots k (t + 1) Y' (fun Y'' => Estep q r F roots s Y'' h)) from
        funext fun Y' => ih (t + 1) Y' h s (by omega)]

/-- The union bound for the children of the open set and the roots. -/
theorem ind_kids_le_YR (Y R : Finset Site) (c : Site) :
    (if c ∈ kids (Y ∪ R) then (1 : ℚ) else 0) ≤
      ∑ x, Tm c x * ((if x ∈ Y then (1 : ℚ) else 0) + (if x ∈ R then 1 else 0)) := by
  refine le_trans (ind_kids_le (Y ∪ R) c) (Finset.sum_le_sum fun x _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Tm_nonneg c x)
  by_cases hY : x ∈ Y
  · have : x ∈ Y ∪ R := Finset.mem_union_left _ hY
    have hr : (0 : ℚ) ≤ (if x ∈ R then 1 else 0) := by split_ifs <;> norm_num
    simp only [if_pos hY, if_pos this]
    linarith
  · by_cases hR : x ∈ R
    · have : x ∈ Y ∪ R := Finset.mem_union_right _ hR
      simp [hY, hR, this]
    · have : x ∉ Y ∪ R := fun h => by
        rcases Finset.mem_union.mp h with h | h
        · exact hY h
        · exact hR h
      simp [hY, hR, this]

/-- The linear form bounding the children indicator. -/
def Lc (roots : ℕ → Finset Site) (s : ℕ) (c : Site) (Y : Finset Site) : ℚ :=
  ∑ x, Tm c x * ((if x ∈ Y then (1 : ℚ) else 0) + (if x ∈ roots s then 1 else 0))

theorem Lc_nonneg (roots : ℕ → Finset Site) (s : ℕ) (c : Site) (Y : Finset Site) :
    0 ≤ Lc roots s c Y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (Tm_nonneg c x)
    (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

theorem Estep_ind_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (Y : Finset Site) (c : Site) :
    Estep q r F roots s Y (fun Y' => if c ∈ Y' then 1 else 0) ≤
      pp q r F s * Lc roots s c Y := by
  have e : Estep q r F roots s Y (fun Y' => if c ∈ Y' then 1 else 0) =
      if c ∈ kids (Y ∪ roots s) then pp q r F s else 0 :=
    piw_mem (q * r s) (F (s + 1)) (kids (Y ∪ roots s)) c (hr.hκ s)
  rw [e]
  have h1 := ind_kids_le_YR Y (roots s) c
  have hp := hr.hpp s
  by_cases hc : c ∈ kids (Y ∪ roots s)
  · rw [if_pos hc]
    rw [if_pos hc] at h1
    calc pp q r F s = pp q r F s * 1 := (mul_one _).symm
      _ ≤ pp q r F s * Lc roots s c Y := mul_le_mul_of_nonneg_left h1 hp
  · rw [if_neg hc]
    exact mul_nonneg hp (Lc_nonneg roots s c Y)

theorem Estep_pair_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (Y : Finset Site) (c c' : Site) (hne : c ≠ c') :
    Estep q r F roots s Y (fun Y' => (if c ∈ Y' then 1 else 0) * (if c' ∈ Y' then 1 else 0)) ≤
      pp q r F s ^ 2 * (Lc roots s c Y * Lc roots s c' Y) := by
  have e : Estep q r F roots s Y (fun Y' => (if c ∈ Y' then 1 else 0) * (if c' ∈ Y' then 1 else 0)) =
      if c ∈ kids (Y ∪ roots s) ∧ c' ∈ kids (Y ∪ roots s) then pp q r F s ^ 2 else 0 := by
    rw [show pp q r F s = F (s + 1) / (q * r s + F (s + 1)) from rfl,
      ← piw_mem2 (q * r s) (F (s + 1)) (kids (Y ∪ roots s)) c c' hne (hr.hκ s)]
    exact Finset.sum_congr rfl fun A _ => by ring
  rw [e]
  have h1 := ind_kids_le_YR Y (roots s) c
  have h2 := ind_kids_le_YR Y (roots s) c'
  have hp : 0 ≤ pp q r F s ^ 2 := sq_nonneg _
  by_cases hc : c ∈ kids (Y ∪ roots s) ∧ c' ∈ kids (Y ∪ roots s)
  · rw [if_pos hc]
    rw [if_pos hc.1] at h1
    rw [if_pos hc.2] at h2
    have h3 : (1 : ℚ) ≤ Lc roots s c Y * Lc roots s c' Y := by
      have : (1 : ℚ) ≤ Lc roots s c Y := h1
      have : (1 : ℚ) ≤ Lc roots s c' Y := h2
      nlinarith
    calc pp q r F s ^ 2 = pp q r F s ^ 2 * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hp
  · rw [if_neg hc]
    exact mul_nonneg hp (mul_nonneg (Lc_nonneg roots s c Y) (Lc_nonneg roots s c' Y))

/-- The marginal `E[c in Y_s]` from the empty start. -/
def uu (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (c : Site) : ℚ :=
  ExY q r F roots s 0 ∅ (fun Y' => if c ∈ Y' then 1 else 0)

/-- The pair marginal `E[c, c' in Y_s]` from the empty start. -/
def vv (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (c c' : Site) : ℚ :=
  ExY q r F roots s 0 ∅ (fun Y' => (if c ∈ Y' then 1 else 0) * (if c' ∈ Y' then 1 else 0))

theorem uu_succ {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (c : Site) :
    uu q r F roots (s + 1) c ≤
      pp q r F s * ∑ x, Tm c x * (uu q r F roots s x + (if x ∈ roots s then 1 else 0)) := by
  unfold uu
  rw [ExY_succ_last q r F roots s 0 ∅ _ s (by omega)]
  refine le_trans (ExY_mono hr roots s 0 ∅ fun Y' => Estep_ind_le hr roots s Y' c) ?_
  rw [ExY_cmul]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hr.hpp s)
  unfold Lc
  rw [ExY_sum hr roots]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ExY_cmul, ExY_add, ExY_const hr]

theorem vv_succ {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (s : ℕ) (c c' : Site) (hne : c ≠ c') :
    vv q r F roots (s + 1) c c' ≤
      pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' *
        (vv q r F roots s x x' + uu q r F roots s x * (if x' ∈ roots s then 1 else 0) +
          (if x ∈ roots s then 1 else 0) * uu q r F roots s x' +
          (if x ∈ roots s then 1 else 0) * (if x' ∈ roots s then 1 else 0)) := by
  unfold vv
  rw [ExY_succ_last q r F roots s 0 ∅ _ s (by omega)]
  refine le_trans (ExY_mono hr roots s 0 ∅ fun Y' => Estep_pair_le hr roots s Y' c c' hne) ?_
  rw [ExY_cmul]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sq_nonneg _)
  have e : ∀ Y' : Finset Site, Lc roots s c Y' * Lc roots s c' Y' =
      ∑ x, ∑ x', Tm c x * Tm c' x' *
        ((if x ∈ Y' then (1 : ℚ) else 0) * (if x' ∈ Y' then 1 else 0) +
          (if x ∈ Y' then 1 else 0) * (if x' ∈ roots s then 1 else 0) +
          (if x ∈ roots s then 1 else 0) * (if x' ∈ Y' then 1 else 0) +
          (if x ∈ roots s then 1 else 0) * (if x' ∈ roots s then 1 else 0)) := by
    intro Y'
    unfold Lc
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => by ring
  rw [show (fun Y' => Lc roots s c Y' * Lc roots s c' Y') = (fun Y' => ∑ x, ∑ x', Tm c x * Tm c' x' *
        ((if x ∈ Y' then (1 : ℚ) else 0) * (if x' ∈ Y' then 1 else 0) +
          (if x ∈ Y' then 1 else 0) * (if x' ∈ roots s then 1 else 0) +
          (if x ∈ roots s then 1 else 0) * (if x' ∈ Y' then 1 else 0) +
          (if x ∈ roots s then 1 else 0) * (if x' ∈ roots s then 1 else 0))) from funext e]
  rw [ExY_sum hr roots]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ExY_sum hr roots]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [ExY_cmul, ExY_add, ExY_add, ExY_add, ExY_const hr]
  have h1 : ExY q r F roots s 0 ∅ (fun Y' => (if x ∈ Y' then (1 : ℚ) else 0) *
      (if x' ∈ roots s then 1 else 0)) = uu q r F roots s x * (if x' ∈ roots s then 1 else 0) := by
    have e : (fun Y' : Finset Site => (if x ∈ Y' then (1 : ℚ) else 0) *
        (if x' ∈ roots s then (1 : ℚ) else 0)) =
        (fun Y' => (if x' ∈ roots s then (1 : ℚ) else 0) * (if x ∈ Y' then 1 else 0)) :=
      funext fun Y' => mul_comm _ _
    rw [e, ExY_cmul]
    unfold uu
    exact mul_comm _ _
  have h2 : ExY q r F roots s 0 ∅ (fun Y' => (if x ∈ roots s then (1 : ℚ) else 0) *
      (if x' ∈ Y' then 1 else 0)) = (if x ∈ roots s then 1 else 0) * uu q r F roots s x' :=
    ExY_cmul q r F roots s 0 ∅ _ _
  rw [h1, h2]

#print axioms uu_succ
#print axioms vv_succ
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
