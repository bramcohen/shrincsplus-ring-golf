import Uniform2754HighSourceOrderedEventDsum
/-!
The first-order loss and its bound (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`ind S x` is the indicator of `x in S`.  The first-order loss at date `s` with open set `Y`:
`gl a b R Y = a * |Y cap R| + b * mrg (Y cup R)` (`a = F_s^-1 - 1`, `b = kappa_s^-1 - 1`).
* `gl_le` : `gl a b R Y <= a * sum_(c in R) ind Y c + b * sum_x (ind Y x + ind R x) * (ind Y (sh x) + ind R (sh x))` (for `a, b >= 0`).
* `ExY_gl_le` : the expectation at date `s` from the empty start is at most
  `Bsum a b R s = a * sum_(c in R) Ubar s c + b * sum_x (Ubar s x * Ubar s (sh x) + Dsum s x (sh x) + Ubar s x * ind R (sh x) + ind R x * Ubar s (sh x) + ind R x * ind R (sh x))`.
* `E1R N` = sum over dates `s <= N` of the expected first-order loss; `E1R_le : E1R <= sum_s Bsum`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

def ind (S : Finset Site) (x : Site) : ℚ := if x ∈ S then 1 else 0

theorem ind_nonneg (S : Finset Site) (x : Site) : 0 ≤ ind S x := by
  unfold ind; split_ifs <;> norm_num

def gl (a b : ℚ) (R Y : Finset Site) : ℚ := a * ((Y ∩ R).card : ℚ) + b * (mrg (Y ∪ R) : ℚ)

theorem card_inter_ind (R Y : Finset Site) : ((Y ∩ R).card : ℚ) = ∑ c ∈ R, ind Y c := by
  unfold ind
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

theorem mrg_le_ind (R Y : Finset Site) :
    (mrg (Y ∪ R) : ℚ) ≤ ∑ x, (ind Y x + ind R x) * (ind Y (sh x) + ind R (sh x)) := by
  have h1 : (mrg (Y ∪ R) : ℚ) ≤ (((Y ∪ R).filter (fun x => sh x ∈ Y ∪ R)).card : ℚ) := by
    exact_mod_cast mrg_le_pairs (Y ∪ R)
  refine le_trans h1 ?_
  have h2 : (Y ∪ R).filter (fun x => sh x ∈ Y ∪ R) =
      Finset.univ.filter (fun x => x ∈ Y ∪ R ∧ sh x ∈ Y ∪ R) := by
    ext x
    simp
  rw [h2, Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun x _ => ?_
  have hA : x ∈ Y ∪ R → 1 ≤ ind Y x + ind R x := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have : ind Y x = 1 := by unfold ind; rw [if_pos h]
      linarith [ind_nonneg R x]
    · have : ind R x = 1 := by unfold ind; rw [if_pos h]
      linarith [ind_nonneg Y x]
  have hB : sh x ∈ Y ∪ R → 1 ≤ ind Y (sh x) + ind R (sh x) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · have : ind Y (sh x) = 1 := by unfold ind; rw [if_pos h]
      linarith [ind_nonneg R (sh x)]
    · have : ind R (sh x) = 1 := by unfold ind; rw [if_pos h]
      linarith [ind_nonneg Y (sh x)]
  by_cases h : x ∈ Y ∪ R ∧ sh x ∈ Y ∪ R
  · rw [if_pos h]
    exact one_le_mul_of_one_le_of_one_le (hA h.1) (hB h.2)
  · rw [if_neg h]
    exact mul_nonneg (add_nonneg (ind_nonneg _ _) (ind_nonneg _ _))
      (add_nonneg (ind_nonneg _ _) (ind_nonneg _ _))

theorem gl_le {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (R Y : Finset Site) :
    gl a b R Y ≤ a * ∑ c ∈ R, ind Y c +
      b * ∑ x, (ind Y x + ind R x) * (ind Y (sh x) + ind R (sh x)) := by
  unfold gl
  rw [card_inter_ind]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mrg_le_ind R Y) hb)

theorem ExY_ind {q : ℚ} {r F : ℕ → ℚ} (roots : ℕ → Finset Site) (s : ℕ) (c : Site) :
    ExY q r F roots s 0 ∅ (fun Y' => ind Y' c) = uu q r F roots s c := rfl

theorem ExY_pair_terms {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    (R : Finset Site) (s : ℕ) (x : Site) :
    ExY q r F roots s 0 ∅ (fun Y' => (ind Y' x + ind R x) * (ind Y' (sh x) + ind R (sh x))) =
      vv q r F roots s x (sh x) + uu q r F roots s x * ind R (sh x) +
        ind R x * uu q r F roots s (sh x) + ind R x * ind R (sh x) := by
  have e : (fun Y' : Finset Site => (ind Y' x + ind R x) * (ind Y' (sh x) + ind R (sh x))) =
      (fun Y' => ((ind Y' x * ind Y' (sh x) + ind R (sh x) * ind Y' x) +
        ind R x * ind Y' (sh x)) + ind R x * ind R (sh x)) := by
    funext Y'
    ring
  rw [e, ExY_add, ExY_add, ExY_add, ExY_cmul, ExY_cmul, ExY_const hr]
  have h1 : (fun Y' : Finset Site => ind Y' x * ind Y' (sh x)) =
      (fun Y' => (if x ∈ Y' then (1 : ℚ) else 0) * (if sh x ∈ Y' then 1 else 0)) := rfl
  rw [h1]
  have h2 : ExY q r F roots s 0 ∅ (fun Y' => if x ∈ Y' then (1 : ℚ) else 0) =
      uu q r F roots s x := rfl
  have h3 : ExY q r F roots s 0 ∅ (fun Y' => if sh x ∈ Y' then (1 : ℚ) else 0) =
      uu q r F roots s (sh x) := rfl
  have h4 : ExY q r F roots s 0 ∅ (fun Y' => (if x ∈ Y' then (1 : ℚ) else 0) *
      (if sh x ∈ Y' then 1 else 0)) = vv q r F roots s x (sh x) := rfl
  have h2' : ExY q r F roots s 0 ∅ (fun Y' => ind Y' x) = uu q r F roots s x := h2
  have h3' : ExY q r F roots s 0 ∅ (fun Y' => ind Y' (sh x)) = uu q r F roots s (sh x) := h3
  rw [h4, h2', h3']
  ring

def Bsum (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℚ) (R : Finset Site) (s : ℕ) : ℚ :=
  a * ∑ c ∈ R, Ubar q r F roots s c + b * ∑ x, (Ubar q r F roots s x * Ubar q r F roots s (sh x) +
    Dsum q r F roots s x (sh x) + Ubar q r F roots s x * ind R (sh x) +
    ind R x * Ubar q r F roots s (sh x) + ind R x * ind R (sh x))

theorem ExY_gl_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (R : Finset Site) (s : ℕ) :
    ExY q r F roots s 0 ∅ (gl a b R) ≤ Bsum q r F roots a b R s := by
  refine le_trans (ExY_mono hr roots s 0 ∅ (fun Y' => gl_le ha hb R Y')) ?_
  rw [ExY_add, ExY_cmul, ExY_cmul, ExY_sum hr roots, ExY_sum hr roots]
  unfold Bsum
  refine add_le_add ?_ ?_
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) ha
    rw [ExY_ind]
    exact uu_le_Ubar hr roots s c
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hb
    rw [ExY_pair_terms hr roots R s x]
    have h1 := vv_le hr roots s x (sh x)
    have h2 := Dbar_le_Dsum hr roots s x (sh x)
    have h3 := mul_le_mul_of_nonneg_right (uu_le_Ubar hr roots s x) (ind_nonneg R (sh x))
    have h4 := mul_le_mul_of_nonneg_left (uu_le_Ubar hr roots s (sh x)) (ind_nonneg R x)
    linarith

/-- The expected first-order loss summed over the dates `s <= N`. -/
def E1R (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ s ∈ Finset.range (N + 1), ExY q r F roots s 0 ∅ (gl (a s) (b s) (roots s))

theorem E1R_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (N : ℕ) :
    E1R q r F roots a b N ≤
      ∑ s ∈ Finset.range (N + 1), Bsum q r F roots (a s) (b s) (roots s) s :=
  Finset.sum_le_sum fun s _ => ExY_gl_le hr roots (ha s) (hb s) (roots s) s

#print axioms ExY_gl_le
#print axioms E1R_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
