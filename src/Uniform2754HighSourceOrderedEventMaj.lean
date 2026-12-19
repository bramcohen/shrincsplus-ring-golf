import Uniform2754HighSourceOrderedEventFwd
/-!
The explicit majorants of the marginals (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

`Ubar s c` solves the marginal recursion with equality (`Ubar 0 = 0`, `Ubar (s+1) c = pp s * sum_x Tm c x * (Ubar s x + [x in roots s])`).
`Dbar s c c'` is the merge correction of the pair majorant: `Dbar (s+1) c c = Ubar (s+1) c - Ubar (s+1) c ^ 2` (the diagonal, where `E[c in Y]^2` is replaced by `E[c in Y]`), and for `c != c'` `Dbar (s+1) c c' = pp s ^ 2 * sum_(x,x') Tm c x * Tm c' x' * Dbar s x x'` (the corrections propagate by pairs of independent chains).
* `uu_le_Ubar` : `uu s c <= Ubar s c`.
* `vv_le` : `vv s c c' <= Ubar s c * Ubar s c' + Dbar s c c'` (all `c`, `c'`).
So the pair marginal is the product of the marginals (independent chains of different roots) plus the correction `Dbar` created at the diagonal (two chains that met: the same-root class).
Rule used: no `congr` on sums over `Site`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- The majorant of the marginals. -/
def Ubar (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) : ℕ → Site → ℚ
  | 0, _ => 0
  | s + 1, c => pp q r F s * ∑ x, Tm c x * (Ubar q r F roots s x + (if x ∈ roots s then 1 else 0))

/-- The merge correction of the pair majorant. -/
def Dbar (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) : ℕ → Site → Site → ℚ
  | 0, _, _ => 0
  | s + 1, c, c' => if c = c' then Ubar q r F roots (s + 1) c - Ubar q r F roots (s + 1) c ^ 2
      else pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' * Dbar q r F roots s x x'

theorem uu_zero (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (c : Site) :
    uu q r F roots 0 c = 0 := by
  unfold uu
  simp [ExY]

theorem vv_zero (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (c c' : Site) :
    vv q r F roots 0 c c' = 0 := by
  unfold vv
  simp [ExY]

theorem vv_diag (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (s : ℕ) (c : Site) :
    vv q r F roots s c c = uu q r F roots s c := by
  unfold vv uu
  have : (fun Y' : Finset Site => (if c ∈ Y' then (1 : ℚ) else 0) * (if c ∈ Y' then 1 else 0)) =
      (fun Y' => if c ∈ Y' then 1 else 0) := by
    funext Y'
    split_ifs <;> norm_num
  rw [this]

theorem uu_le_Ubar {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) :
    ∀ s c, uu q r F roots s c ≤ Ubar q r F roots s c := by
  intro s
  induction s with
  | zero => intro c; rw [uu_zero]; exact le_rfl
  | succ s ih =>
    intro c
    refine le_trans (uu_succ hr roots s c) ?_
    show _ ≤ pp q r F s * ∑ x, Tm c x * (Ubar q r F roots s x + (if x ∈ roots s then 1 else 0))
    refine mul_le_mul_of_nonneg_left ?_ (hr.hpp s)
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (add_le_add (ih x) le_rfl) (Tm_nonneg c x)

theorem vv_le {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (roots : ℕ → Finset Site) :
    ∀ s c c', vv q r F roots s c c' ≤
      Ubar q r F roots s c * Ubar q r F roots s c' + Dbar q r F roots s c c' := by
  intro s
  induction s with
  | zero => intro c c'; rw [vv_zero]; simp [Ubar, Dbar]
  | succ s ih =>
    intro c c'
    by_cases hcc : c = c'
    · subst hcc
      rw [vv_diag]
      have h1 := uu_le_Ubar hr roots (s + 1) c
      have : Dbar q r F roots (s + 1) c c =
          Ubar q r F roots (s + 1) c - Ubar q r F roots (s + 1) c ^ 2 := by
        simp only [Dbar.eq_2, if_true]
      rw [this]
      nlinarith
    · have h0 := vv_succ hr roots s c c' hcc
      have hp := hr.hpp s
      have e : Dbar q r F roots (s + 1) c c' =
          pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' * Dbar q r F roots s x x' := by
        simp only [Dbar.eq_2, if_neg hcc]
      rw [e]
      refine le_trans h0 ?_
      -- bound the inner brackets by the majorants
      have hb : ∀ x x' : Site, Tm c x * Tm c' x' *
          (vv q r F roots s x x' + uu q r F roots s x * (if x' ∈ roots s then 1 else 0) +
            (if x ∈ roots s then 1 else 0) * uu q r F roots s x' +
            (if x ∈ roots s then 1 else 0) * (if x' ∈ roots s then 1 else 0)) ≤
          Tm c x * Tm c' x' * ((Ubar q r F roots s x + (if x ∈ roots s then 1 else 0)) *
            (Ubar q r F roots s x' + (if x' ∈ roots s then 1 else 0)) +
            Dbar q r F roots s x x') := by
        intro x x'
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Tm_nonneg c x) (Tm_nonneg c' x'))
        have i1 := ih x x'
        have i2 := uu_le_Ubar hr roots s x
        have i3 := uu_le_Ubar hr roots s x'
        have r1 : (0 : ℚ) ≤ (if x ∈ roots s then 1 else 0) := by split_ifs <;> norm_num
        have r2 : (0 : ℚ) ≤ (if x' ∈ roots s then 1 else 0) := by split_ifs <;> norm_num
        nlinarith [mul_le_mul_of_nonneg_right i2 r2, mul_le_mul_of_nonneg_left i3 r1]
      have hsum : ∑ x, ∑ x', Tm c x * Tm c' x' *
          (vv q r F roots s x x' + uu q r F roots s x * (if x' ∈ roots s then 1 else 0) +
            (if x ∈ roots s then 1 else 0) * uu q r F roots s x' +
            (if x ∈ roots s then 1 else 0) * (if x' ∈ roots s then 1 else 0)) ≤
          ∑ x, ∑ x', Tm c x * Tm c' x' * ((Ubar q r F roots s x + (if x ∈ roots s then 1 else 0)) *
            (Ubar q r F roots s x' + (if x' ∈ roots s then 1 else 0)) + Dbar q r F roots s x x') :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => hb x x'
      have hexp : pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' *
          ((Ubar q r F roots s x + (if x ∈ roots s then 1 else 0)) *
            (Ubar q r F roots s x' + (if x' ∈ roots s then 1 else 0)) + Dbar q r F roots s x x') =
          Ubar q r F roots (s + 1) c * Ubar q r F roots (s + 1) c' +
            pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' * Dbar q r F roots s x x' := by
        show _ = (pp q r F s * ∑ x, Tm c x * (Ubar q r F roots s x + (if x ∈ roots s then 1 else 0))) *
          (pp q r F s * ∑ x, Tm c' x * (Ubar q r F roots s x + (if x ∈ roots s then 1 else 0))) + _
        rw [mul_mul_mul_comm, ← sq, Finset.sum_mul_sum, ← mul_add, ← Finset.sum_add_distrib]
        refine congrArg (pp q r F s ^ 2 * ·) ?_
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x' _ => by ring
      calc pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' *
            (vv q r F roots s x x' + uu q r F roots s x * (if x' ∈ roots s then 1 else 0) +
              (if x ∈ roots s then 1 else 0) * uu q r F roots s x' +
              (if x ∈ roots s then 1 else 0) * (if x' ∈ roots s then 1 else 0))
          ≤ pp q r F s ^ 2 * ∑ x, ∑ x', Tm c x * Tm c' x' *
              ((Ubar q r F roots s x + (if x ∈ roots s then 1 else 0)) *
                (Ubar q r F roots s x' + (if x' ∈ roots s then 1 else 0)) +
                Dbar q r F roots s x x') :=
            mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
        _ = _ := hexp

#print axioms uu_le_Ubar
#print axioms vv_le
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
