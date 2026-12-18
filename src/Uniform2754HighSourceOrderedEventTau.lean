import Uniform2754HighSourceOrderedEventE1
/-!
The remainder `tau` of the ordered-cells cover route, as a definition (danieljperry-c1).
No `sorry`.  Additive.

`DnR` (amine, `...OrderedEventNormRecR`) is the expectation over the cover process of the product
over dates of the loss `l_s = (F_s)^-|Y ∩ roots s| * kappa_s^-mrg (Y ∪ roots s)`.

**Events.**  A potential loss event is a root hit `(s, c)` with `c ∈ roots s` (it occurs when
`c ∈ Y_s`, weight `a_s`) or a partner pair `(s, x)` (it occurs when `x` and `sh x` are both in
`Y_s ∪ roots s`, weight `b_s`).  With clipped weights `a_s >= max (F_s^-1 - 1) 0` and
`b_s >= max (kappa_s^-1 - 1) 0`, and `mrg Z <= pairsOf Z` (`mrg_le_pairs`),

  `l_s <= (1 + a_s)^|Y ∩ roots s| * (1 + b_s)^pairsOf (Y ∪ roots s) = prod over events e at s of (1 + c_e 1_e)`.

`DU` is the same recursion as `DnR` with that upper loss, so `DU = E[prod over all events of
(1 + c_e 1_e)] = sum over finite sets S of events of (prod c_e) * P(all of S occur)`.
The `S = ∅` term is 1, the `|S| = 1` terms are `E1P` (the expected first-order loss `glP`), and

  `tauR := DU - 1 - E1P`

is exactly the `|S| >= 2` part.  It is a **definition**, not a hypothesis.

* `DnR_le_DU` : `DnR n t Y <= DU n t Y`.
* `DnR_le_tau` : `DnR N 0 ∅ <= 1 + E1P N + tauR N`.
* `E1P_le` : `E1P N <= sum over s <= N of Bsum (a s) (b s) (roots s) s`, the same explicit bound
  as `E1R_le` (the proof of `gl_le` already goes through the pair count), so the kernel-checked
  `E1 <= 1/1000` rows apply to `E1P` unchanged.

What remains is a bound on `tauR` (the tree-graph bound on k-point probabilities).  The moment
route `prod l <= exp (sum (l - 1))` is withdrawn: it needs an exponential moment and one merge
alone has `l - 1 >= b`, about `1023 .. 2047` at `q = 1`.
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The number of partner pairs inside a set. -/
def pairsOf (Z : Finset Site) : ℕ := (Z.filter fun x => sh x ∈ Z).card

/-- The cover recursion with the event-product loss. -/
def DU (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) :
    ℕ → ℕ → Finset Site → ℚ
  | 0, t, Y => (1 + a t) ^ (Y ∩ roots t).card
  | n + 1, t, Y => (1 + a t) ^ (Y ∩ roots t).card *
      ((1 + b t) ^ pairsOf (Y ∪ roots t) *
      ∑ A ∈ (kids (Y ∪ roots t)).powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ ((kids (Y ∪ roots t)).card - A.card) /
          (q * r t + F (t + 1)) ^ (kids (Y ∪ roots t)).card) *
          DU q r F roots a b n (t + 1) (kids (Y ∪ roots t) \ A))

theorem wt_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (t : ℕ) (K A : Finset Site) :
    0 ≤ (q * r t) ^ A.card * F (t + 1) ^ (K.card - A.card) / (q * r t + F (t + 1)) ^ K.card :=
  div_nonneg (mul_nonneg (pow_nonneg (hr.hw t) _) (pow_nonneg (hr.hF _) _))
    (pow_nonneg (hr.hκ0 t) _)

theorem DnR_nonneg {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) :
    ∀ (n t : ℕ) (Y : Finset Site), 0 ≤ DnR q r F roots n t Y := by
  intro n
  induction n with
  | zero =>
    intro t Y
    exact pow_nonneg (inv_nonneg.mpr (hr.hF t)) _
  | succ n ih =>
    intro t Y
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (hr.hF t)) _)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (hr.hκ0 t)) _)
        (Finset.sum_nonneg fun A _ => mul_nonneg (wt_nonneg hr t _ A) (ih (t + 1) _)))

/-- `DnR` is bounded by the event-product recursion. -/
theorem DnR_le_DU {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, (F t)⁻¹ ≤ 1 + a t) (hb0 : ∀ t, 0 ≤ b t)
    (hb : ∀ t, (q * r t + F (t + 1))⁻¹ ≤ 1 + b t) :
    ∀ (n t : ℕ) (Y : Finset Site), DnR q r F roots n t Y ≤ DU q r F roots a b n t Y := by
  intro n
  induction n with
  | zero =>
    intro t Y
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hr.hF t)) (ha t) _
  | succ n ih =>
    intro t Y
    have h1 : ((F t)⁻¹) ^ (Y ∩ roots t).card ≤ (1 + a t) ^ (Y ∩ roots t).card :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hr.hF t)) (ha t) _
    have one : (1 : ℚ) ≤ 1 + b t := by linarith [hb0 t]
    have h2 : ((q * r t + F (t + 1))⁻¹) ^ mrg (Y ∪ roots t) ≤
        (1 + b t) ^ pairsOf (Y ∪ roots t) :=
      le_trans (pow_le_pow_left₀ (inv_nonneg.mpr (hr.hκ0 t)) (hb t) _)
        (pow_le_pow_right₀ one (mrg_le_pairs _))
    have h3 : ∑ A ∈ (kids (Y ∪ roots t)).powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ ((kids (Y ∪ roots t)).card - A.card) /
          (q * r t + F (t + 1)) ^ (kids (Y ∪ roots t)).card) *
          DnR q r F roots n (t + 1) (kids (Y ∪ roots t) \ A) ≤
        ∑ A ∈ (kids (Y ∪ roots t)).powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ ((kids (Y ∪ roots t)).card - A.card) /
          (q * r t + F (t + 1)) ^ (kids (Y ∪ roots t)).card) *
          DU q r F roots a b n (t + 1) (kids (Y ∪ roots t) \ A) :=
      Finset.sum_le_sum fun A _ =>
        mul_le_mul_of_nonneg_left (ih (t + 1) _) (wt_nonneg hr t _ A)
    have s0 : 0 ≤ ∑ A ∈ (kids (Y ∪ roots t)).powerset,
        ((q * r t) ^ A.card * F (t + 1) ^ ((kids (Y ∪ roots t)).card - A.card) /
          (q * r t + F (t + 1)) ^ (kids (Y ∪ roots t)).card) *
          DnR q r F roots n (t + 1) (kids (Y ∪ roots t) \ A) :=
      Finset.sum_nonneg fun A _ => mul_nonneg (wt_nonneg hr t _ A) (DnR_nonneg hr roots n _ _)
    have a0 : 0 ≤ (1 + a t) ^ (Y ∩ roots t).card :=
      le_trans (pow_nonneg (inv_nonneg.mpr (hr.hF t)) _) h1
    have b0 : 0 ≤ (1 + b t) ^ pairsOf (Y ∪ roots t) := pow_nonneg (by linarith [hb0 t]) _
    exact mul_le_mul h1 (mul_le_mul h2 h3 s0 b0)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr (hr.hκ0 t)) _) s0) a0

/-! ### The first-order part and the remainder -/

/-- The first-order loss at one date, counted by events. -/
def glP (a b : ℚ) (R Y : Finset Site) : ℚ :=
  a * ((Y ∩ R).card : ℚ) + b * (pairsOf (Y ∪ R) : ℚ)

theorem pairsOf_le_ind (R Y : Finset Site) :
    (pairsOf (Y ∪ R) : ℚ) ≤ ∑ x, (ind Y x + ind R x) * (ind Y (sh x) + ind R (sh x)) := by
  have h2 : (Y ∪ R).filter (fun x => sh x ∈ Y ∪ R) =
      Finset.univ.filter (fun x => x ∈ Y ∪ R ∧ sh x ∈ Y ∪ R) := by
    ext x
    simp
  unfold pairsOf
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

theorem glP_le {a b : ℚ} (hb : 0 ≤ b) (R Y : Finset Site) :
    glP a b R Y ≤ a * ∑ c ∈ R, ind Y c +
      b * ∑ x, (ind Y x + ind R x) * (ind Y (sh x) + ind R (sh x)) := by
  unfold glP
  rw [card_inter_ind]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pairsOf_le_ind R Y) hb)

theorem ExY_glP_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (R : Finset Site) (s : ℕ) :
    ExY q r F roots s 0 ∅ (glP a b R) ≤ Bsum q r F roots a b R s := by
  refine le_trans (ExY_mono hr roots s 0 ∅ (fun Y' => glP_le hb R Y')) ?_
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

/-- The expected first-order loss, counted by events, over the dates `s <= N`. -/
def E1P (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : ℚ :=
  ∑ s ∈ Finset.range (N + 1), ExY q r F roots s 0 ∅ (glP (a s) (b s) (roots s))

theorem E1P_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s) (N : ℕ) :
    E1P q r F roots a b N ≤
      ∑ s ∈ Finset.range (N + 1), Bsum q r F roots (a s) (b s) (roots s) s :=
  Finset.sum_le_sum fun s _ => ExY_glP_le hr roots (ha s) (hb s) (roots s) s

/-- **The remainder**: the part of the event expansion with at least two events. -/
def tauR (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ) (N : ℕ) : ℚ :=
  DU q r F roots a b N 0 ∅ - 1 - E1P q r F roots a b N

/-- `DnR <= 1 + E1P + tauR`, with `tauR` a definition. -/
theorem DnR_le_tau {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site)
    {a b : ℕ → ℚ} (ha : ∀ t, (F t)⁻¹ ≤ 1 + a t) (hb0 : ∀ t, 0 ≤ b t)
    (hb : ∀ t, (q * r t + F (t + 1))⁻¹ ≤ 1 + b t) (N : ℕ) :
    DnR q r F roots N 0 ∅ ≤ 1 + E1P q r F roots a b N + tauR q r F roots a b N := by
  have h := DnR_le_DU hr roots ha hb0 hb N 0 ∅
  unfold tauR
  linarith

#print axioms DnR_le_DU
#print axioms E1P_le
#print axioms DnR_le_tau
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
