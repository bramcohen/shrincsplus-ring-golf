import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Field.Rat
/-!
The gas of runs with site-dependent activities and runs of length at least two (danieljperry-c1).
DRAFT, checked standalone (not built in the chain).  No `sorry`.  Additive, new names.  No blanket Mathlib import.

Sites `i, i+1, ..` in chain order with activities `a i >= 0` (`kap` at a kid site, `eta * kap` at an orphan site, `0` at an
unavailable site).  A run is a block of at least two consecutive occupied sites and costs `u` once.
`Z3 u a m i = (E, O1, O2)` : the partition functions of the `m` sites from `i` on, given that the previous site is empty
(`E`), is the first site of a run (`O1`: the run must go on), or is a later site of a run (`O2`).
`Z3_le` : a CERTIFICATE lemma.  Given per-site factors `f i >= 1` and `th i >= 1` with
  `1 + a i * th (i+1) <= th i * f i`   and   `f (i+1) + u * a i * a (i+1) * th (i+2) <= f i * f (i+1)`,
then `E <= prod f`, `O2 <= th i * prod f`.
Instances: kid sites only: `f = lam`, `th = 1 / (lam - kap)`, needs `u kap^2 <= lam (lam - 1)(lam - kap)`;
an orphan pair in the open: `f i = 1 + u a i a (i+1) th (i+2)` with `th` close to 1, i.e. the plain first-order pair weight.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-- `(E, O1, O2)` for the `m` sites starting at `i`. -/
def Z3 (u : ℚ) (a : ℕ → ℚ) : ℕ → ℕ → ℚ × ℚ × ℚ
  | 0, _ => (1, 0, 1)
  | m + 1, i =>
    ((Z3 u a m (i + 1)).1 + u * a i * (Z3 u a m (i + 1)).2.1,
      a i * (Z3 u a m (i + 1)).2.2,
      (Z3 u a m (i + 1)).1 + a i * (Z3 u a m (i + 1)).2.2)

/-- The product of the site factors of the `m` sites starting at `i`. -/
def Pf (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | m + 1, i => f i * Pf f m (i + 1)

theorem Pf_pos {f : ℕ → ℚ} (hf : ∀ i, 1 ≤ f i) : ∀ m i, 0 < Pf f m i := by
  intro m
  induction m with
  | zero => intro i; simp [Pf]
  | succ m ih =>
    intro i
    simp only [Pf]
    exact mul_pos (by linarith [hf i]) (ih _)

theorem Z3_le {u : ℚ} {a f th : ℕ → ℚ} (hu : 0 ≤ u) (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, 1 ≤ f i)
    (hth : ∀ i, 1 ≤ th i)
    (hO : ∀ i, 1 + a i * th (i + 1) ≤ th i * f i)
    (hE : ∀ i, f (i + 1) + u * a i * a (i + 1) * th (i + 2) ≤ f i * f (i + 1)) :
    ∀ m i, 0 ≤ (Z3 u a m i).1 ∧ 0 ≤ (Z3 u a m i).2.1 ∧ 0 ≤ (Z3 u a m i).2.2 ∧
      (Z3 u a m i).1 ≤ Pf f m i ∧
      (Z3 u a m i).2.1 * f i ≤ a i * th (i + 1) * Pf f m i ∧
      (Z3 u a m i).2.2 ≤ th i * Pf f m i := by
  intro m
  induction m with
  | zero =>
    intro i
    simp only [Z3, Pf, mul_one]
    refine ⟨zero_le_one, le_rfl, zero_le_one, le_rfl, ?_, hth i⟩
    have := mul_nonneg (ha i) (le_trans zero_le_one (hth (i + 1)))
    linarith
  | succ m ih =>
    intro i
    obtain ⟨hE0, hO10, hO20, hEb, hO1b, hO2b⟩ := ih (i + 1)
    have hP := Pf_pos hf m (i + 1)
    have hfi : 0 < f i := by linarith [hf i]
    have hfi1 : 0 < f (i + 1) := by linarith [hf (i + 1)]
    have hai := ha i
    have hua : 0 ≤ u * a i := mul_nonneg hu hai
    simp only [Z3, Pf]
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
    · -- E
      have h1 : u * a i * ((Z3 u a m (i + 1)).2.1 * f (i + 1)) ≤
          u * a i * (a (i + 1) * th (i + 2) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO1b hua
      have h2 : f (i + 1) * (Z3 u a m (i + 1)).1 ≤ f (i + 1) * Pf f m (i + 1) :=
        mul_le_mul_of_nonneg_left hEb hfi1.le
      have h3 : (f (i + 1) + u * a i * a (i + 1) * th (i + 2)) * Pf f m (i + 1) ≤
          f i * f (i + 1) * Pf f m (i + 1) := mul_le_mul_of_nonneg_right (hE i) hP.le
      have h4 : f (i + 1) * ((Z3 u a m (i + 1)).1 + u * a i * (Z3 u a m (i + 1)).2.1) ≤
          f (i + 1) * (f i * Pf f m (i + 1)) := by nlinarith
      exact le_of_mul_le_mul_left h4 hfi1
    · -- O1
      have h1 : a i * (Z3 u a m (i + 1)).2.2 ≤ a i * (th (i + 1) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO2b hai
      nlinarith
    · -- O2
      have h1 : a i * (Z3 u a m (i + 1)).2.2 ≤ a i * (th (i + 1) * Pf f m (i + 1)) :=
        mul_le_mul_of_nonneg_left hO2b hai
      have h2 : (1 + a i * th (i + 1)) * Pf f m (i + 1) ≤ th i * f i * Pf f m (i + 1) :=
        mul_le_mul_of_nonneg_right (hO i) hP.le
      nlinarith

#print axioms Z3_le
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
