import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Real.Basic

/-! # The stage chain on transcript fibers (CERT.3.2.7, shared with the fresh case)

See docs/reduction/SignLogCapMomentChain2752.md. The induction of SignerReplayPrice2752.md,
section "Conditional cost of the remaining stages", on a finite table space:

* `back`: the backward stage values `Y N = Yout`, `Y n = A n * Y (n+1) + f n * v`.
* `back_nonneg`: they are nonnegative.
* `chain_fiber`: on every class `c` of the entry transcript `τ n` of a reached stage,
  `𝔼 [τ n = c ∧ reach n] Q n ≤ Y n * 𝔼 [τ n = c ∧ reach n]`, from the pointwise step, the reach
  and measurability facts, and the per-stage laws `hS`, `hF` (the fresh physical indicator laws,
  taken as given).
* `firstAfter`, `stageEnd`, `stageObs`: stage ends by first hitting and the stage classes.
* `hit_chain`: `chain_fiber` for first-hitting stages. Refinement and measurability come from
  `hdet` (an equal observation at `T` fixes the run up to `T`) and `hmono`.
-/

namespace Alias29.U2752.LogCap.Price
namespace Chain
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false

/-- Backward stage values. -/
def back (N : ℕ) (A f : ℕ → ℝ) (v Yout : ℝ) (n : ℕ) : ℝ :=
  if n < N then A n * back N A f v Yout (n + 1) + f n * v else Yout
termination_by N - n

theorem back_lt {N : ℕ} {A f : ℕ → ℝ} {v Yout : ℝ} {n : ℕ} (h : n < N) :
    back N A f v Yout n = A n * back N A f v Yout (n + 1) + f n * v := by
  rw [back, if_pos h]

theorem back_ge {N : ℕ} {A f : ℕ → ℝ} {v Yout : ℝ} {n : ℕ} (h : ¬ n < N) :
    back N A f v Yout n = Yout := by
  rw [back, if_neg h]

theorem back_nonneg {N : ℕ} {A f : ℕ → ℝ} {v Yout : ℝ} (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hv : 0 ≤ v) (hY : 0 ≤ Yout) (n : ℕ) : 0 ≤ back N A f v Yout n := by
  suffices key : ∀ k n, N - n = k → 0 ≤ back N A f v Yout n from key _ n rfl
  intro k
  induction k with
  | zero =>
    intro n hn
    rw [back_ge (by omega)]
    exact hY
  | succ k ih =>
    intro n hn
    rw [back_lt (by omega)]
    exact add_nonneg (mul_nonneg (hA n) (ih (n + 1) (by omega))) (mul_nonneg (hf n) hv)

variable {X T : Type} [Fintype X]

theorem partition (τ : X → T) (g : X → ℝ) :
    (𝔼 x : X, g x) = ∑ c ∈ univ.image τ, 𝔼 x : X, if τ x = c then g x else 0 := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq (univ.image τ) (τ x) (fun _ => g x),
    if_pos (mem_image_of_mem τ (mem_univ x))]

/-- **The stage chain.** -/
theorem chain_fiber (N : ℕ) (τ : ℕ → X → T) (reach S F : ℕ → X → Prop) (C : ℕ → X → ℕ)
    (Q : ℕ → X → ℝ) (R v Yout : ℝ) (A f : ℕ → ℝ)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hstep : ∀ n, n < N → ∀ x, reach n x →
      Q n x ≤ (if S n x then R ^ C n x * Q (n + 1) x else 0) +
        (if F n x then R ^ C n x * v else 0))
    (hreach : ∀ n, n < N → ∀ x, reach n x → S n x → reach (n + 1) x)
    (hrefine : ∀ n, n < N → ∀ x y, τ (n + 1) x = τ (n + 1) y → τ n x = τ n y)
    (hmeas : ∀ n, n < N → ∀ x y, τ (n + 1) x = τ (n + 1) y →
      (reach n x ↔ reach n y) ∧ (S n x ↔ S n y) ∧ C n x = C n y)
    (hS : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) ≤
        A n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0)
    (hF : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x else 0) ≤
        f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0)
    (hend : ∀ x, reach N x → Q N x ≤ Yout) :
    ∀ n, n ≤ N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0) ≤
        back N A f v Yout n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0 := by
  suffices key : ∀ k n, n + k = N → ∀ c,
      (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0) ≤
        back N A f v Yout n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0 by
    intro n hn c
    exact key (N - n) n (by omega) c
  intro k
  induction k with
  | zero =>
    intro n hn c
    have hN : ¬ n < N := by omega
    have hn' : n = N := by omega
    rw [back_ge hN, Finset.mul_expect]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases h : τ n x = c ∧ reach n x
    · rw [if_pos h, if_pos h, mul_one]
      have e := hend x (hn' ▸ h.2)
      rw [hn']
      exact e
    · rw [if_neg h, if_neg h, mul_zero]
  | succ k ih =>
    intro n hn c
    have hlt : n < N := by omega
    have ih' := ih (n + 1) (by omega)
    have hY' : 0 ≤ back N A f v Yout (n + 1) := back_nonneg hA hf hv hY (n + 1)
    -- the pointwise step
    have step : (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0) ≤
        (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) +
        (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) := by
      rw [← Finset.expect_add_distrib]
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases h : τ n x = c ∧ reach n x
      · have e1 : (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) =
            if S n x then R ^ C n x * Q (n + 1) x else 0 := by
          by_cases hs : S n x
          · rw [if_pos ⟨h.1, h.2, hs⟩, if_pos hs]
          · rw [if_neg (fun h' => hs h'.2.2), if_neg hs]
        have e2 : (if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) =
            if F n x then R ^ C n x * v else 0 := by
          by_cases hs : F n x
          · rw [if_pos ⟨h.1, h.2, hs⟩, if_pos hs]
          · rw [if_neg (fun h' => hs h'.2.2), if_neg hs]
        rw [if_pos h, e1, e2]
        exact hstep n hlt x h.2
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩),
          add_zero]
    -- failures
    have fail : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) ≤
        v * (f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) := by
      have e : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x * v else 0) =
          v * 𝔼 x : X, if τ n x = c ∧ reach n x ∧ F n x then R ^ C n x else 0 := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun x _ => ?_
        by_cases h : τ n x = c ∧ reach n x ∧ F n x
        · rw [if_pos h, if_pos h, mul_comm]
        · rw [if_neg h, if_neg h, mul_zero]
      rw [e]
      exact mul_le_mul_of_nonneg_left (hF n hlt c) hv
    -- passes, split over the outgoing classes
    have pass : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) ≤
        back N A f v Yout (n + 1) *
          𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0 := by
      have p1 : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) =
          ∑ c' ∈ univ.image (τ (n + 1)), 𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) else 0 :=
        partition (τ (n + 1)) _
      have p2 : (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) =
          ∑ c' ∈ univ.image (τ (n + 1)), 𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) else 0 :=
        partition (τ (n + 1)) _
      rw [p1, p2, Finset.mul_sum]
      refine Finset.sum_le_sum fun c' _ => ?_
      by_cases hex : ∃ y, τ (n + 1) y = c' ∧ (τ n y = c ∧ reach n y ∧ S n y)
      · obtain ⟨y, hy, hGy⟩ := hex
        have onc : ∀ x, τ (n + 1) x = c' →
            (τ n x = c ∧ reach n x ∧ S n x) ∧ C n x = C n y ∧ reach (n + 1) x := by
          intro x hx
          have e := hmeas n hlt x y (hx.trans hy.symm)
          have e2 := hrefine n hlt x y (hx.trans hy.symm)
          have Gx : τ n x = c ∧ reach n x ∧ S n x :=
            ⟨e2.trans hGy.1, e.1.mpr hGy.2.1, e.2.1.mpr hGy.2.2⟩
          exact ⟨Gx, e.2.2, hreach n hlt x Gx.2.1 Gx.2.2⟩
        have hl : (𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) else 0) =
            R ^ C n y * 𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then Q (n + 1) x else 0 := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun x _ => ?_
          by_cases hx : τ (n + 1) x = c'
          · obtain ⟨Gx, Cx, rx⟩ := onc x hx
            rw [if_pos hx, if_pos Gx, if_pos ⟨hx, rx⟩, Cx]
          · rw [if_neg hx, if_neg (fun h => hx h.1), mul_zero]
        have hr : (𝔼 x : X, if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) else 0) =
            R ^ C n y * 𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then (1 : ℝ) else 0 := by
          rw [Finset.mul_expect]
          refine Finset.expect_congr rfl fun x _ => ?_
          by_cases hx : τ (n + 1) x = c'
          · obtain ⟨Gx, Cx, rx⟩ := onc x hx
            rw [if_pos hx, if_pos Gx, if_pos ⟨hx, rx⟩, Cx, mul_one]
          · rw [if_neg hx, if_neg (fun h => hx h.1), mul_zero]
        rw [hl, hr]
        calc R ^ C n y * (𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then Q (n + 1) x else 0)
            ≤ R ^ C n y * (back N A f v Yout (n + 1) *
                𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then (1 : ℝ) else 0) :=
              mul_le_mul_of_nonneg_left (ih' c') (pow_nonneg hR _)
          _ = back N A f v Yout (n + 1) * (R ^ C n y *
                𝔼 x : X, if τ (n + 1) x = c' ∧ reach (n + 1) x then (1 : ℝ) else 0) := by ring
      · simp only [not_exists, not_and] at hex
        have zl : ∀ x, (if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x * Q (n + 1) x else 0) else 0) =
            (0 : ℝ) := by
          intro x
          by_cases hx : τ (n + 1) x = c'
          · rw [if_pos hx, if_neg (fun h => hex x hx h.1 h.2.1 h.2.2)]
          · rw [if_neg hx]
        have zr : ∀ x, (if τ (n + 1) x = c' then
            (if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) else 0) = (0 : ℝ) := by
          intro x
          by_cases hx : τ (n + 1) x = c'
          · rw [if_pos hx, if_neg (fun h => hex x hx h.1 h.2.1 h.2.2)]
          · rw [if_neg hx]
        simp only [zl, zr, Finset.expect_const_zero, mul_zero, le_refl]
    have passS := mul_le_mul_of_nonneg_left (hS n hlt c) hY'
    rw [back_lt hlt]
    calc (𝔼 x : X, if τ n x = c ∧ reach n x then Q n x else 0)
        ≤ _ := step
      _ ≤ back N A f v Yout (n + 1) *
            (𝔼 x : X, if τ n x = c ∧ reach n x ∧ S n x then R ^ C n x else 0) +
          v * (f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) := add_le_add pass fail
      _ ≤ back N A f v Yout (n + 1) *
            (A n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) +
          v * (f n * 𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0) :=
        add_le_add passS le_rfl
      _ = (A n * back N A f v Yout (n + 1) + f n * v) *
            𝔼 x : X, if τ n x = c ∧ reach n x then (1 : ℝ) else 0 := by ring

#print axioms back_nonneg
#print axioms partition
#print axioms chain_fiber

/-! ### Stages ended by first hitting -/

section FirstHit
variable {St O : Type} (run : X → ℕ → St) (obs : ℕ → X → O)

/-- The first time `m ≥ a` with `P m (run x m)`, or `a` if there is none. -/
def firstAfter (P : ℕ → St → Prop) (a : ℕ) (x : X) : ℕ :=
  if h : ∃ m, a ≤ m ∧ P m (run x m) then Nat.find h else a

theorem le_firstAfter (P : ℕ → St → Prop) (a : ℕ) (x : X) : a ≤ firstAfter run P a x := by
  unfold firstAfter
  split
  · rename_i h
    exact (Nat.find_spec h).1
  · exact le_rfl

theorem firstAfter_spec {P : ℕ → St → Prop} {a : ℕ} {x : X} (h : ∃ m, a ≤ m ∧ P m (run x m)) :
    P (firstAfter run P a x) (run x (firstAfter run P a x)) := by
  unfold firstAfter
  rw [dif_pos h]
  exact (Nat.find_spec h).2

/-- No hit strictly between `a` and the first hit. -/
theorem firstAfter_min {P : ℕ → St → Prop} {a : ℕ} {x : X} {m : ℕ} (ha : a ≤ m)
    (hm : m < firstAfter run P a x) : ¬ P m (run x m) := by
  intro hp
  have h : ∃ m, a ≤ m ∧ P m (run x m) := ⟨m, ha, hp⟩
  unfold firstAfter at hm
  rw [dif_pos h] at hm
  exact Nat.find_min h hm ⟨ha, hp⟩

/-- Stage ends: `e 0 = e0`, `e (n+1)` the first stop of stage `n` at or after `e n`. -/
def stageEnd (e0 : X → ℕ) (Stop : ℕ → ℕ → St → Prop) : ℕ → X → ℕ
  | 0, x => e0 x
  | n + 1, x => firstAfter run (Stop n) (stageEnd e0 Stop n x) x

theorem stageEnd_succ (e0 : X → ℕ) (Stop : ℕ → ℕ → St → Prop) (n : ℕ) (x : X) :
    stageEnd run e0 Stop (n + 1) x = firstAfter run (Stop n) (stageEnd run e0 Stop n x) x := rfl

theorem stageEnd_mono (e0 : X → ℕ) (Stop : ℕ → ℕ → St → Prop) (x : X) :
    Monotone fun n => stageEnd run e0 Stop n x :=
  monotone_nat_of_le_succ fun n => le_firstAfter run (Stop n) _ x

/-- The stage-`n` entry class: the stage ends so far, and the observation at `e n`. -/
def stageObs (e0 : X → ℕ) (Stop : ℕ → ℕ → St → Prop) (n : ℕ) (x : X) : (ℕ → ℕ) × O :=
  (fun k => if k ≤ n then stageEnd run e0 Stop k x else 0, obs (stageEnd run e0 Stop n x) x)

variable {run obs}

theorem stageObs_times {e0 : X → ℕ} {Stop : ℕ → ℕ → St → Prop} {n : ℕ} {x y : X}
    (e : stageObs run obs e0 Stop n x = stageObs run obs e0 Stop n y) {k : ℕ} (hk : k ≤ n) :
    stageEnd run e0 Stop k x = stageEnd run e0 Stop k y := by
  have := congrFun (congrArg Prod.fst e) k
  simp only [stageObs, if_pos hk] at this
  exact this

theorem stageObs_refine
    (hmono : ∀ T T' x y, T ≤ T' → obs T' x = obs T' y → obs T x = obs T y)
    {e0 : X → ℕ} {Stop : ℕ → ℕ → St → Prop} {n : ℕ} {x y : X}
    (e : stageObs run obs e0 Stop (n + 1) x = stageObs run obs e0 Stop (n + 1) y) :
    stageObs run obs e0 Stop n x = stageObs run obs e0 Stop n y := by
  have tn := stageObs_times e (Nat.le_succ n)
  have tn1 := stageObs_times e le_rfl
  have o : obs (stageEnd run e0 Stop (n + 1) x) x = obs (stageEnd run e0 Stop (n + 1) x) y := by
    have := congrArg Prod.snd e
    simp only [stageObs] at this
    rw [this, tn1]
  have o' := hmono _ _ x y (stageEnd_mono run e0 Stop x (Nat.le_succ n)) o
  unfold stageObs
  refine Prod.ext (funext fun k => ?_) ?_
  · by_cases hk : k ≤ n
    · simp only [if_pos hk]
      exact stageObs_times e (Nat.le_succ_of_le hk)
    · simp only [if_neg hk]
  · simp only
    rw [← tn]
    exact o'

/-- A function of the time and the state at a stage end up to `n` is fixed by the stage-`n`
class. -/
theorem stageObs_atEnd {α : Type}
    (hdet : ∀ T x y, obs T x = obs T y → ∀ m, m ≤ T → run x m = run y m)
    {e0 : X → ℕ} {Stop : ℕ → ℕ → St → Prop} {n : ℕ} {x y : X}
    (e : stageObs run obs e0 Stop n x = stageObs run obs e0 Stop n y) (g : ℕ → St → α)
    {k : ℕ} (hk : k ≤ n) :
    g (stageEnd run e0 Stop k x) (run x (stageEnd run e0 Stop k x)) =
      g (stageEnd run e0 Stop k y) (run y (stageEnd run e0 Stop k y)) := by
  have tk := stageObs_times e hk
  have tn := stageObs_times e le_rfl
  have o : obs (stageEnd run e0 Stop n x) x = obs (stageEnd run e0 Stop n x) y := by
    have := congrArg Prod.snd e
    simp only [stageObs] at this
    rw [this, tn]
  have r := hdet _ x y o _ (stageEnd_mono run e0 Stop x hk)
  rw [← tk, r]

/-- **The stage chain with first-hitting stage ends.** Stage `n` runs from `e n` to `e (n+1)`;
it passes if `Pass n` holds at its end and fails if `Fail n` does; its cost is the growth of
`cost` over it; the chain is entered where `r0` holds at `e 0`. The class of stage `n` is
`stageObs n`. `hdet`: an equal observation at time `T` fixes the run up to `T`. `hmono`: the
observations refine in time. -/
theorem hit_chain (N : ℕ) (e0 : X → ℕ) (Stop Pass Fail : ℕ → ℕ → St → Prop)
    (r0 : ℕ → St → Prop) (cost : ℕ → St → ℕ) (Q : ℕ → X → ℝ) (R v Yout : ℝ) (A f : ℕ → ℝ)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hdet : ∀ T x y, obs T x = obs T y → ∀ m, m ≤ T → run x m = run y m)
    (hmono : ∀ T T' x y, T ≤ T' → obs T' x = obs T' y → obs T x = obs T y)
    (hstep : ∀ n, n < N → ∀ x,
      r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) →
      (∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) →
      Q n x ≤ (if Pass n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
          then R ^ (cost (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) -
            cost (stageEnd run e0 Stop n x) (run x (stageEnd run e0 Stop n x))) * Q (n + 1) x
          else 0) +
        (if Fail n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
          then R ^ (cost (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) -
            cost (stageEnd run e0 Stop n x) (run x (stageEnd run e0 Stop n x))) * v
          else 0))
    (hS : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) ∧
            ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) ∧
          Pass n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (cost (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) -
          cost (stageEnd run e0 Stop n x) (run x (stageEnd run e0 Stop n x))) else 0) ≤
        A n * 𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) ∧
            ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) then (1 : ℝ) else 0)
    (hF : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) ∧
            ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) ∧
          Fail n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (cost (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) -
          cost (stageEnd run e0 Stop n x) (run x (stageEnd run e0 Stop n x))) else 0) ≤
        f n * 𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) ∧
            ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) then (1 : ℝ) else 0)
    (hend : ∀ x, r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) →
      (∀ k, k < N → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) → Q N x ≤ Yout) :
    ∀ c, (𝔼 x : X, if stageObs run obs e0 Stop 0 x = c ∧
          r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) then Q 0 x else 0) ≤
        back N A f v Yout 0 * 𝔼 x : X, if stageObs run obs e0 Stop 0 x = c ∧
          r0 (stageEnd run e0 Stop 0 x) (run x (stageEnd run e0 Stop 0 x)) then (1 : ℝ) else 0 := by
  set e := stageEnd run e0 Stop with he
  let S : ℕ → X → Prop := fun n x => Pass n (e (n + 1) x) (run x (e (n + 1) x))
  let F : ℕ → X → Prop := fun n x => Fail n (e (n + 1) x) (run x (e (n + 1) x))
  let reach : ℕ → X → Prop := fun n x => r0 (e 0 x) (run x (e 0 x)) ∧ ∀ k, k < n → S k x
  let C : ℕ → X → ℕ := fun n x => cost (e (n + 1) x) (run x (e (n + 1) x)) -
    cost (e n x) (run x (e n x))
  have main := chain_fiber N (stageObs run obs e0 Stop) reach S F C Q R v Yout A f hR hv hY hA hf
    (fun n hn x hx => hstep n hn x hx.1 hx.2)
    (fun n _ x hx hs => ⟨hx.1, fun k hk => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hx.2 k hk
      · exact hs⟩)
    (fun n _ x y h => stageObs_refine hmono h)
    (fun n _ x y h => by
      have at0 := stageObs_atEnd hdet h (fun t s => r0 t s) (Nat.zero_le (n + 1))
      have atS : ∀ k, k < n + 1 → (S k x ↔ S k y) := fun k hk => by
        have := stageObs_atEnd hdet h (fun t s => Pass k t s) (Nat.succ_le_of_lt hk)
        exact Iff.of_eq this
      refine ⟨?_, atS n (Nat.lt_succ_self n), ?_⟩
      · refine and_congr (Iff.of_eq at0) (forall_congr' fun k => imp_congr_right fun hk => ?_)
        exact atS k (Nat.lt_succ_of_lt hk)
      · have c1 := stageObs_atEnd hdet h (fun t s => cost t s) le_rfl
        have c0 := stageObs_atEnd hdet h (fun t s => cost t s) (Nat.le_succ n)
        change cost (e (n + 1) x) (run x (e (n + 1) x)) - cost (e n x) (run x (e n x)) =
          cost (e (n + 1) y) (run y (e (n + 1) y)) - cost (e n y) (run y (e n y))
        rw [c1, c0])
    (fun n hn c => by convert hS n hn c) (fun n hn c => by convert hF n hn c)
    (fun x hx => hend x hx.1 hx.2) 0 (Nat.zero_le N)
  intro c
  have m := main c
  have e1 : ∀ x, (reach 0 x ↔ r0 (e 0 x) (run x (e 0 x))) := fun x =>
    ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩⟩
  simp only [e1] at m
  convert m using 3

end FirstHit

#print axioms firstAfter_spec
#print axioms firstAfter_min
#print axioms stageObs_refine
#print axioms stageObs_atEnd
#print axioms hit_chain

end
end Chain
end Alias29.U2752.LogCap.Price
