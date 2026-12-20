import Uniform2754ChainWarmProofTraceShadowCube
import Uniform2754ChainWarmProofTraceShadowRound

namespace WarmCore.Intake.Shadow
open Finset Proposal

theorem cubeFactor_nonneg : 0 ≤ cubeFactor := by
  unfold cubeFactor
  exact add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (by decide) _))

variable {σ τ : Type} {size : σ → ℕ} {x : σ}

/-- Compare the rows before and after rounding the cube. The source and
arrival counts must agree, but the q-independent multiplier may increase. -/
structure Row.CubeBound (A B : Row σ size x) : Prop where
  count : A.count = B.count
  source : ∀ i < A.count, A.source i = B.source i
  arrivals : ∀ i < A.count, (A.edge i).j = (B.edge i).j
  scale : ∀ i < A.count, (A.edge i).scale ≤ cubeFactor * (B.edge i).scale

theorem Row.CubeBound.apply {A B : Row σ size x} (h : A.CubeBound B)
    (q : ℕ) {W V : σ → ℚ} {a : ℚ} (ha : 0 ≤ a) (hv : ∀ i, 0 ≤ V i)
    (hw : ∀ i, W i ≤ a * V i) :
    A.applyQ q W ≤ a * cubeFactor * B.applyQ q V := by
  unfold applyQ
  rw [← h.count, Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [A.fits, B.fits, h.source i hi', h.arrivals i hi']
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (hw _) (Nat.cast_nonneg _))
    (h.scale i hi') (A.edge i).nonneg
    (mul_nonneg (mul_nonneg ha (hv _)) (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by ring)

variable {actual exactRows : ℕ → (x : σ) → Row σ size x}
  {q : ℕ} {start base : σ → ℚ}

theorem ideal_nonneg (R : ℕ → (x : σ) → Row σ size x) (q : ℕ)
    (hb : ∀ x, 0 ≤ base x) (n : ℕ) : ∀ x, 0 ≤ idealRun R q base n x := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    intro x
    exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (ih _) (Nat.cast_nonneg _))
      (((R n x).edge i).nonneg)

theorem ideal_cube_bound (hc : ∀ n < 6, ∀ x, (actual n x).CubeBound (exactRows n x))
    (hb : ∀ x, 0 ≤ base x) (hs : ∀ x, start x ≤ cubeFactor * base x)
    (q n : ℕ) (hn : n ≤ 6) :
    ∀ x, idealRun actual q start n x ≤ cubeFactor^(n+1) * idealRun exactRows q base n x := by
  induction n with
  | zero => simpa only [idealRun, Nat.zero_add, pow_one] using hs
  | succ n ih =>
    intro x
    rw [pow_succ]
    exact (hc n hn x).apply q (pow_nonneg cubeFactor_nonneg _)
      (ideal_nonneg exactRows q hb n) (ih (by omega))

/-- Applying a nonnegative common weight (age and feed factors) to a
decoded cube entry preserves the comparison required by Row.CubeBound. -/
theorem weighted_amount_upper {x d : ℕ} (hd : 0 < d) (hsize : d ≤ 2^476)
    {w : ℚ} (hw : 0 ≤ w) :
    w * ((amount (encode x d) 0 : ℚ) / 2^500) ≤ cubeFactor * (w * ((x : ℚ) / d)) := by
  rw [mul_left_comm cubeFactor w]
  exact mul_le_mul_of_nonneg_left (amount_upper hd hsize) hw

/-- One factor for the root and one for each of the six transitions,
independent of the thirteen integer ceilings. -/
theorem RoundedTrace.cube_gross {N : ℕ} (hq : q ≤ N) (p : ℚ) (seed : σ → ℕ → ℚ)
    {late L : ℚ} (T : RoundedTrace actual τ q late start)
    (hc : ∀ n < 6, ∀ x, (actual n x).CubeBound (exactRows n x))
    (hL : 1 < L) (hlate : L ≤ late) (hp : 0 ≤ p) (hs : ∀ x d, 0 ≤ seed x d)
    (h0 : ∀ x, 0 ≤ start x)
    (hr : ∀ x, start x ≤ cubeFactor * evalK N p q (size x) (seed x))
    (gross : LinearRow σ) :
    gross.eval (T.state 6) ≤ inflation L ^ 13 * cubeFactor ^ 7 *
      gross.eval (fun x => evalK N p q (size x) (formalRun exactRows N seed 6 x)) := by
  have ha : inflation late ≤ inflation L := by
    unfold inflation
    rw [div_le_div_iff₀ (by linarith : 0 < late - 1) (by linarith : 0 < L - 1)]
    nlinarith
  have hb (i : σ) : 0 ≤ evalK N p q (size i) (seed i) :=
    mul_nonneg (pow_nonneg hp q) (sum_nonneg fun d _ =>
      mul_nonneg (hs i d) (Nat.cast_nonneg _))
  have h := ideal_cube_bound hc hb hr q 6 le_rfl
  rw [← eval_formalRun exactRows hq p seed 6] at h
  apply gross.bound
  intro i
  rw [mul_assoc]
  exact (T.bound (hL.trans_le hlate) ha h0 6 i).trans
    (mul_le_mul_of_nonneg_left (h i) (pow_nonneg (inflation_nonneg hL) _))

#print axioms weighted_amount_upper
#print axioms RoundedTrace.cube_gross
end WarmCore.Intake.Shadow
