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
* `tail_chain`: the fresh tail `Q n = R ^ (fee - blocks at e n) * V`, with the pointwise step
  proved from `hcover`, `hpass`, `hfail`, `hblocks`.
* `tail_fiber_sets`: the bound restated on class sets (a finite class index), in the form of
  `htail_fiber` of `replay_of_unread`.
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

/-- A first hit is preserved when the stop decisions agree through the reference hit. -/
theorem firstAfter_eq_of_hit_iff {P Q : ℕ → St → Prop} {a : ℕ} {x y : X}
    (hit : ∃ m, a ≤ m ∧ P m (run x m))
    (agree : ∀ k ≤ firstAfter run P a x, P k (run x k) ↔ Q k (run y k)) :
    firstAfter run Q a y = firstAfter run P a x := by
  let n := firstAfter run P a x
  have atN : Q n (run y n) := (agree n le_rfl).mp (firstAfter_spec run hit)
  have hit' : ∃ m, a ≤ m ∧ Q m (run y m) := ⟨n, le_firstAfter run P a x, atN⟩
  have earlier : firstAfter run Q a y ≤ n := by
    change firstAfter run Q a y ≤ n
    unfold firstAfter
    rw [dif_pos hit']
    exact Nat.find_min' hit' ⟨le_firstAfter run P a x, atN⟩
  refine le_antisymm earlier ?_
  have atOld : P (firstAfter run Q a y) (run x (firstAfter run Q a y)) :=
    (agree _ earlier).mpr (firstAfter_spec run hit')
  exact le_of_not_gt (fun lt =>
    firstAfter_min run (le_firstAfter run Q a y) lt atOld)

/-- An observed first hit is preserved by replay of the entire prefix through that hit. -/
theorem firstAfter_eq_of_prefix {P : ℕ → St → Prop} {a : ℕ} {x y : X}
    (hit : ∃ m, a ≤ m ∧ P m (run x m))
    (prefix : ∀ k ≤ firstAfter run P a x, run x k = run y k) :
    firstAfter run P a y = firstAfter run P a x :=
  firstAfter_eq_of_hit_iff run hit (fun k hk => by rw [prefix k hk])

/-- Include the global fuel limit as a stop so a bounded first hit always exists. -/
def atOrLimit (limit : ℕ) (P : ℕ → St → Prop) (n : ℕ) (state : St) : Prop :=
  n = limit ∨ P n state

/-- First stop at or after the start, with exhaustion at the fuel limit. -/
def boundedFirstAfter (limit : ℕ) (P : ℕ → St → Prop) (a : Fin (limit + 1)) (x : X) :
    Fin (limit + 1) :=
  ⟨firstAfter run (atOrLimit limit P) a.val x, by
    have atLimit : a.val ≤ limit ∧ atOrLimit limit P limit (run x limit) :=
      ⟨Nat.le_of_lt_succ a.isLt, Or.inl rfl⟩
    have hit : ∃ n, a.val ≤ n ∧ atOrLimit limit P n (run x n) := ⟨limit, atLimit⟩
    unfold firstAfter
    rw [dif_pos hit]
    exact Nat.lt_succ_of_le (Nat.find_min' hit atLimit)⟩

theorem le_boundedFirstAfter (limit : ℕ) (P : ℕ → St → Prop) (a : Fin (limit + 1)) (x : X) :
    a.val ≤ (boundedFirstAfter run limit P a x).val :=
  le_firstAfter run (atOrLimit limit P) a.val x

theorem boundedFirstAfter_spec (limit : ℕ) (P : ℕ → St → Prop) (a : Fin (limit + 1)) (x : X) :
    let n := (boundedFirstAfter run limit P a x).val
    n = limit ∨ P n (run x n) :=
  firstAfter_spec run ⟨limit, Nat.le_of_lt_succ a.isLt, Or.inl rfl⟩

theorem boundedFirstAfter_eq_of_hit_iff {limit : ℕ} {P Q : ℕ → St → Prop}
    {a : Fin (limit + 1)} {x y : X}
    (agree : ∀ n ≤ (boundedFirstAfter run limit P a x).val, P n (run x n) ↔ Q n (run y n)) :
    boundedFirstAfter run limit Q a y = boundedFirstAfter run limit P a x := by
  apply Fin.ext
  change firstAfter run (atOrLimit limit Q) a.val y =
    firstAfter run (atOrLimit limit P) a.val x
  have hit : ∃ n, a.val ≤ n ∧ atOrLimit limit P n (run x n) :=
    ⟨limit, Nat.le_of_lt_succ a.isLt, Or.inl rfl⟩
  exact firstAfter_eq_of_hit_iff run hit (fun n hn => or_congr Iff.rfl (agree n hn))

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

theorem stageObs_refine_le
    (hmono : ∀ T T' x y, T ≤ T' → obs T' x = obs T' y → obs T x = obs T y)
    {e0 : X → ℕ} {Stop : ℕ → ℕ → St → Prop} {k n : ℕ} (hk : k ≤ n) {x y : X}
    (e : stageObs run obs e0 Stop n x = stageObs run obs e0 Stop n y) :
    stageObs run obs e0 Stop k x = stageObs run obs e0 Stop k y := by
  induction hk with
  | refl => exact e
  | step _ ih => exact ih (stageObs_refine hmono e)

/-- **The stage chain with first-hitting stage ends.** Stage `n` runs from `e n` to `e (n+1)`;
it passes if `Pass n` holds at its end and fails if `Fail n` does; its cost is the growth of
`cost` over it; the chain is entered on the event `r0`, fixed by the stage-0 class (`hr0`). The
class of stage `n` is `stageObs n`. `hdet`: an equal observation at time `T` fixes the run up to
`T`. `hmono`: the observations refine in time. -/
theorem hit_chain (N : ℕ) (e0 : X → ℕ) (Stop Pass Fail : ℕ → ℕ → St → Prop)
    (r0 : X → Prop) (cost : ℕ → St → ℕ) (Q : ℕ → X → ℝ) (R v Yout : ℝ) (A f : ℕ → ℝ)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hdet : ∀ T x y, obs T x = obs T y → ∀ m, m ≤ T → run x m = run y m)
    (hmono : ∀ T T' x y, T ≤ T' → obs T' x = obs T' y → obs T x = obs T y)
    (hr0 : ∀ x y, stageObs run obs e0 Stop 0 x = stageObs run obs e0 Stop 0 y → (r0 x ↔ r0 y))
    (hstep : ∀ n, n < N → ∀ x, r0 x →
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
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) ∧
          Pass n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (cost (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) -
          cost (stageEnd run e0 Stop n x) (run x (stageEnd run e0 Stop n x))) else 0) ≤
        A n * 𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) then (1 : ℝ) else 0)
    (hF : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) ∧
          Fail n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (cost (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) -
          cost (stageEnd run e0 Stop n x) (run x (stageEnd run e0 Stop n x))) else 0) ≤
        f n * 𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) then (1 : ℝ) else 0)
    (hend : ∀ x, r0 x →
      (∀ k, k < N → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) → Q N x ≤ Yout) :
    ∀ c, (𝔼 x : X, if stageObs run obs e0 Stop 0 x = c ∧ r0 x then Q 0 x else 0) ≤
        back N A f v Yout 0 * 𝔼 x : X, if stageObs run obs e0 Stop 0 x = c ∧ r0 x then (1 : ℝ) else 0 := by
  set e := stageEnd run e0 Stop with he
  let S : ℕ → X → Prop := fun n x => Pass n (e (n + 1) x) (run x (e (n + 1) x))
  let F : ℕ → X → Prop := fun n x => Fail n (e (n + 1) x) (run x (e (n + 1) x))
  let reach : ℕ → X → Prop := fun n x => r0 x ∧ ∀ k, k < n → S k x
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
      have at0 := hr0 x y (stageObs_refine_le hmono (Nat.zero_le (n + 1)) h)
      have atS : ∀ k, k < n + 1 → (S k x ↔ S k y) := fun k hk => by
        have := stageObs_atEnd hdet h (fun t s => Pass k t s) (Nat.succ_le_of_lt hk)
        exact Iff.of_eq this
      refine ⟨?_, atS n (Nat.lt_succ_self n), ?_⟩
      · refine and_congr at0 (forall_congr' fun k => imp_congr_right fun hk => ?_)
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
  have e1 : ∀ x, (reach 0 x ↔ r0 x) := fun x =>
    ⟨fun h => h.1, fun h => ⟨h, fun k hk => absurd hk (Nat.not_lt_zero k)⟩⟩
  simp only [e1] at m
  convert m using 3

/-- **The fresh tail as a first-hitting chain.** `Q n = R ^ (fee - blocks at e n) * V`. The
pointwise step comes from: every reached stage ends in a pass or a failure (`hcover`); at a pass
the fee is not below the blocks (`hpass`); at a failure the fee is the blocks and `V ≤ v`
(`hfail`); blocks grow along the run (`hblocks`). -/
theorem tail_chain (N : ℕ) (e0 : X → ℕ) (Stop Pass Fail : ℕ → ℕ → St → Prop)
    (r0 : X → Prop) (blocks : St → ℕ) (fee : X → ℕ) (V : X → ℝ) (R v Yout : ℝ) (A f : ℕ → ℝ)
    (hR1 : 1 ≤ R) (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hV0 : ∀ x, 0 ≤ V x)
    (hdet : ∀ T x y, obs T x = obs T y → ∀ m, m ≤ T → run x m = run y m)
    (hmono : ∀ T T' x y, T ≤ T' → obs T' x = obs T' y → obs T x = obs T y)
    (hr0 : ∀ x y, stageObs run obs e0 Stop 0 x = stageObs run obs e0 Stop 0 y → (r0 x ↔ r0 y))
    (hblocks : ∀ x a b, a ≤ b → blocks (run x a) ≤ blocks (run x b))
    (hcover : ∀ n, n < N → ∀ x, r0 x →
      (∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) →
      Pass n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) ∨
        Fail n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)))
    (hpass : ∀ n, n < N → ∀ x, r0 x →
      (∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) →
      Pass n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) →
      blocks (run x (stageEnd run e0 Stop (n + 1) x)) ≤ fee x)
    (hfail : ∀ n, n < N → ∀ x, r0 x →
      (∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) →
      Fail n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x)) →
      fee x ≤ blocks (run x (stageEnd run e0 Stop (n + 1) x)) ∧ V x ≤ v)
    (hS : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) ∧
          Pass n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (blocks (run x (stageEnd run e0 Stop (n + 1) x)) -
          blocks (run x (stageEnd run e0 Stop n x))) else 0) ≤
        A n * 𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) then (1 : ℝ) else 0)
    (hF : ∀ n, n < N → ∀ c,
      (𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) ∧
          Fail n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (blocks (run x (stageEnd run e0 Stop (n + 1) x)) -
          blocks (run x (stageEnd run e0 Stop n x))) else 0) ≤
        f n * 𝔼 x : X, if stageObs run obs e0 Stop n x = c ∧
          (r0 x ∧ ∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
              (run x (stageEnd run e0 Stop (k + 1) x))) then (1 : ℝ) else 0)
    (hend : ∀ x, r0 x →
      (∀ k, k < N → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) →
      R ^ (fee x - blocks (run x (stageEnd run e0 Stop N x))) * V x ≤ Yout) :
    ∀ c, (𝔼 x : X, if stageObs run obs e0 Stop 0 x = c ∧ r0 x then
          R ^ (fee x - blocks (run x (e0 x))) * V x else 0) ≤
        back N A f v Yout 0 * 𝔼 x : X, if stageObs run obs e0 Stop 0 x = c ∧ r0 x then (1 : ℝ) else 0 := by
  have main := hit_chain N e0 Stop Pass Fail r0 (fun _ st => blocks st)
    (fun n x => R ^ (fee x - blocks (run x (stageEnd run e0 Stop n x))) * V x) R v Yout A f
    (le_trans zero_le_one hR1) hv hY hA hf hdet hmono hr0 ?_ hS hF hend
  · exact main
  have hR : 0 ≤ R := le_trans zero_le_one hR1
  intro n hn x hx hprev
  set a := blocks (run x (stageEnd run e0 Stop n x))
  set b := blocks (run x (stageEnd run e0 Stop (n + 1) x))
  have hab : a ≤ b := hblocks x _ _ (stageEnd_mono run e0 Stop x (Nat.le_succ n))
  have hC : 0 ≤ R ^ (b - a) := pow_nonneg hR _
  rcases hcover n hn x hx hprev with hp | hfl
  · have hb := hpass n hn x hx hprev hp
    have e : fee x - a = (b - a) + (fee x - b) := by omega
    have q : R ^ (fee x - a) * V x = R ^ (b - a) * (R ^ (fee x - b) * V x) := by
      rw [e, pow_add, mul_assoc]
    rw [if_pos hp]
    have hfl0 : 0 ≤ (if Fail n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (b - a) * v else 0) := by
      split
      · exact mul_nonneg hC hv
      · exact le_rfl
    change R ^ (fee x - a) * V x ≤ R ^ (b - a) * (R ^ (fee x - b) * V x) + _
    rw [q]
    exact le_add_of_nonneg_right hfl0
  · obtain ⟨hfe, hV⟩ := hfail n hn x hx hprev hfl
    rw [if_pos hfl]
    have hpl0 : 0 ≤ (if Pass n (stageEnd run e0 Stop (n + 1) x) (run x (stageEnd run e0 Stop (n + 1) x))
        then R ^ (b - a) * (R ^ (fee x - b) * V x) else 0) := by
      split
      · exact mul_nonneg hC (mul_nonneg (pow_nonneg hR _) (hV0 x))
      · exact le_rfl
    change R ^ (fee x - a) * V x ≤ _ + R ^ (b - a) * v
    have e : fee x - a ≤ b - a := by omega
    calc R ^ (fee x - a) * V x ≤ R ^ (b - a) * V x :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR1 e) (hV0 x)
      _ ≤ R ^ (b - a) * v := mul_le_mul_of_nonneg_left hV hC
      _ ≤ _ := le_add_of_nonneg_left hpl0

/-- Before the end of stage `n`, with every earlier stage passed, no bad state occurs: bad states
are stops and passes are not bad. -/
theorem stage_quiet (e0 : X → ℕ) (Stop Pass : ℕ → ℕ → St → Prop) (Bad : ℕ → St → Prop)
    (hBad : ∀ n m st, Bad m st → Stop n m st) (hPass : ∀ n m st, Pass n m st → ¬ Bad m st)
    (x : X) : ∀ n, (∀ k, k < n → Pass k (stageEnd run e0 Stop (k + 1) x)
        (run x (stageEnd run e0 Stop (k + 1) x))) →
      ∀ m, e0 x ≤ m → m < stageEnd run e0 Stop (n + 1) x → ¬ Bad m (run x m) := by
  intro n
  induction n with
  | zero =>
    intro _ m h0 h1 hb
    exact firstAfter_min run h0 h1 (hBad 0 m _ hb)
  | succ n ih =>
    intro hp m h0 h1 hb
    rcases lt_trichotomy m (stageEnd run e0 Stop (n + 1) x) with hl | he | hg
    · exact ih (fun k hk => hp k (Nat.lt_succ_of_lt hk)) m h0 hl hb
    · exact hPass n _ _ (hp n (Nat.lt_succ_self n)) (he ▸ hb)
    · exact firstAfter_min run hg.le h1 (hBad (n + 1) m _ hb)

/-- The class of `x` under `O` as a set: a finite class index for any `O`. -/
theorem classSet_eq {P : Type} (O : X → P) {x z : X} :
    {y | O y = O x} = {y | O y = O z} ↔ O x = O z := by
  constructor
  · intro h
    have hx : x ∈ {y | O y = O x} := rfl
    rw [h] at hx
    exact hx
  · intro h
    ext y
    simp only [Set.mem_setOf_eq, h]

/-- **`htail_fiber` form.** A chain bound on the classes of `O`, restated on the class sets, with
the entry event `r0` widened to `Ev` and the value `Y0` raised to `Y`. -/
theorem tail_fiber_sets {P : Type} (O : X → P) (r0 Ev : X → Prop) (W : X → ℝ) (Y0 Y : ℝ)
    (hchain : ∀ c, (𝔼 x : X, if O x = c ∧ r0 x then W x else 0) ≤
      Y0 * 𝔼 x : X, if O x = c ∧ r0 x then (1 : ℝ) else 0)
    (hY0 : 0 ≤ Y0) (hY : Y0 ≤ Y) (hEv : ∀ x, r0 x → Ev x) (d : Set X) :
    (𝔼 x : X, if {y | O y = O x} = d then (if r0 x then W x else 0) else 0) ≤
      Y * 𝔼 x : X, if {y | O y = O x} = d then (if Ev x then (1 : ℝ) else 0) else 0 := by
  by_cases hd : ∃ z, {y | O y = O z} = d
  · obtain ⟨z, rfl⟩ := hd
    have l : (𝔼 x : X, if {y | O y = O x} = {y | O y = O z} then (if r0 x then W x else 0) else 0) =
        𝔼 x : X, if O x = O z ∧ r0 x then W x else 0 := by
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases h : O x = O z
      · rw [if_pos ((classSet_eq O).mpr h)]
        by_cases hr : r0 x
        · rw [if_pos hr, if_pos ⟨h, hr⟩]
        · rw [if_neg hr, if_neg fun h' => hr h'.2]
      · rw [if_neg fun h' => h ((classSet_eq O).mp h'), if_neg fun h' => h h'.1]
    have r : (𝔼 x : X, if {y | O y = O x} = {y | O y = O z} then
        (if Ev x then (1 : ℝ) else 0) else 0) = 𝔼 x : X, if O x = O z ∧ Ev x then (1 : ℝ) else 0 := by
      refine Finset.expect_congr rfl fun x _ => ?_
      by_cases h : O x = O z
      · rw [if_pos ((classSet_eq O).mpr h)]
        by_cases hr : Ev x
        · rw [if_pos hr, if_pos ⟨h, hr⟩]
        · rw [if_neg hr, if_neg fun h' => hr h'.2]
      · rw [if_neg fun h' => h ((classSet_eq O).mp h'), if_neg fun h' => h h'.1]
    have mono : (𝔼 x : X, if O x = O z ∧ r0 x then (1 : ℝ) else 0) ≤
        𝔼 x : X, if O x = O z ∧ Ev x then (1 : ℝ) else 0 := by
      refine Finset.expect_le_expect fun x _ => ?_
      by_cases h : O x = O z ∧ r0 x
      · rw [if_pos h, if_pos ⟨h.1, hEv x h.2⟩]
      · rw [if_neg h]
        split <;> norm_num
    have nn : 0 ≤ 𝔼 x : X, if O x = O z ∧ Ev x then (1 : ℝ) else 0 :=
      Finset.expect_nonneg fun x _ => by split <;> norm_num
    rw [l, r]
    calc _ ≤ Y0 * 𝔼 x : X, if O x = O z ∧ r0 x then (1 : ℝ) else 0 := hchain (O z)
      _ ≤ Y0 * 𝔼 x : X, if O x = O z ∧ Ev x then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left mono hY0
      _ ≤ Y * 𝔼 x : X, if O x = O z ∧ Ev x then (1 : ℝ) else 0 := mul_le_mul_of_nonneg_right hY nn
  · have z : ∀ x, {y | O y = O x} ≠ d := fun x h => hd ⟨x, h⟩
    have l : (𝔼 x : X, if {y | O y = O x} = d then (if r0 x then W x else 0) else 0) = 0 :=
      Finset.expect_eq_zero fun x _ => if_neg (z x)
    have r : (𝔼 x : X, if {y | O y = O x} = d then (if Ev x then (1 : ℝ) else 0) else 0) = 0 :=
      Finset.expect_eq_zero fun x _ => if_neg (z x)
    rw [l, r, mul_zero]

end FirstHit

#print axioms firstAfter_spec
#print axioms firstAfter_min
#print axioms firstAfter_eq_of_prefix
#print axioms boundedFirstAfter_spec
#print axioms boundedFirstAfter_eq_of_hit_iff
#print axioms stageObs_refine
#print axioms stageObs_atEnd
#print axioms stageObs_refine_le
#print axioms hit_chain
#print axioms tail_chain
#print axioms stage_quiet
#print axioms tail_fiber_sets

end
end Chain
end Alias29.U2752.LogCap.Price
