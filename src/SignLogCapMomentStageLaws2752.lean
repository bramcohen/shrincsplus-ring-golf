import SignLogCapMomentTranscript2752

/-! # Conditional stage recurrence, width averaging, and `StageLaws`
(`7.8.5`, `7.8.5.1–5`)

Formalizes `docs/reduction/SignerReplayPrice2752.md` §§3–4 and
`docs/reduction/SignerFreshArrays2752.md`:
* **§1 (Transcript fiber partition)**: `expect_partition`, `expect_le_of_fibers`.
* **§2 (Conditional stage recurrence, `7.8.5.5`)**: `stage_recurrence_fiber`, `stageRec`,
  `stageRec_nonneg`.
* **§3 (Width-affine mean and `6/5` cap, `7.8.5.5`)**: `width_affine_mean`, `width_affine_cap`.
* **§4 (Concrete `sheetInner` plumbing)**: defines `sheetInner` directly from `weight`,
  `p.owner`, `p.gain`, and `p.loss` so `ownerCost_sheetInner`, `ht0_sheetInner`, and
  `ht1_sheetInner` hold by `le_rfl`. Note: this is interface plumbing only — the actual
  mathematical obligations of `7.8.5.3`, `7.8.5.4`, `7.8.5.5.1–4`, and `7.8.7` sit in `hfresh_w`
  and `hinner`.
* **§5 (`skip_of_unread`, `7.8.5.2`)**: proves `part p t i j .skip ≤ weight t i j * p.skip j`
  by applying `fiber_skip_le` (`Uniform2752.PhysSelect.skip_le`) and `PhysSelect.nums.1`
  (`lastMax ≤ acceptance / 360`) on each unread-scan transcript fiber.
* **§6 (`fresh_of_fibers`, `7.8.5.5`)**: proves `part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 +
  weight t i j * p.loss 2 j` by applying `fiber_fresh_le` (`Uniform2752.PhysSelect.fresh_le`)
  per width `w : Width`, summing over widths via `width_affine_mean`, and summing over transcript
  fibers via `expect_partition`.
* **§7 (`stageLaws_of_sheet`, `7.8.5`)**: assembles all five fields of `StageLaws p t` on
  `D → BitVec 256` by wiring `frozen_of_segments`, `skip_of_unread`, `ht0_sheetInner`,
  `ht1_sheetInner`, and `fresh_of_fibers`.

Separate census rows supplying the physical inputs:
* `7.8.5.6` / `7.8.5.6.5`: unread scan coordinate invariance `hinv` on each transcript fiber.
* `7.8.5.3`, `7.8.5.4`, `7.8.5.5.1–4`, `7.8.7`: the four conditional fresh-stage bounds and
  owner cost yielding `hfresh_w` and `hinner`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open Uniform2752.Digest (Place Mark acceptance lastMax)
open Uniform2752.Loop (History)
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Retry (widthIndex)
open Uniform2752.PhysSelect (nums)
open Uniform2752.Service.TariffRerun.Strict2752 (strict2752)
open Finset BigOperators
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

/-! ## 1. Finite transcript partition -/

/-- Partition any expectation `𝔼 x, f x` over the fibers of `τ : X → T`. -/
theorem expect_partition {X T : Type} [Fintype X] [Fintype T]
    (τ : X → T) (f : X → ℝ) :
    (𝔼 x : X, f x) = ∑ c : T, 𝔼 x : X, if τ x = c then f x else 0 := by
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq' univ (τ x) (fun _ => f x), if_pos (mem_univ _)]

/-- Fiberwise bound summed over all transcript classes `c : T`. -/
theorem expect_le_of_fibers {X T : Type} [Fintype X] [Fintype T]
    (τ : X → T) (f g : X → ℝ) (B : ℝ)
    (h : ∀ c : T,
      (𝔼 x : X, if τ x = c then f x else 0) ≤
        (𝔼 x : X, if τ x = c then g x else 0) * B) :
    (𝔼 x : X, f x) ≤ (𝔼 x : X, g x) * B := by
  rw [expect_partition τ f, expect_partition τ g, Finset.sum_mul]
  exact Finset.sum_le_sum fun c _ => h c

/-! ## 2. Conditional stage recurrence (`7.8.5.5`, `SignerReplayPrice2752.md` §3) -/

/-- One-stage conditional recurrence on a transcript fiber `τ x = c` with fixed incoming cost `b₀`. -/
theorem stage_recurrence_fiber {X T : Type} [Fintype X]
    (τ : X → T) (c : T) (b₀ : ℕ)
    (S F : X → Prop) (C : X → ℕ) (Q : X → ℝ)
    (A f Y_next v : ℝ) (hY : 0 ≤ Y_next) (hv : 0 ≤ v)
    (hQ : ∀ x, τ x = c →
      Q x ≤ (if S x then blockRate BUDGET_SIGN ^ (b₀ + C x) * Y_next else 0) +
            (if F x then blockRate BUDGET_SIGN ^ (b₀ + C x) * v else 0))
    (hS : (𝔼 x : X, if τ x = c ∧ S x then blockRate BUDGET_SIGN ^ C x else 0) ≤
      (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * A)
    (hF : (𝔼 x : X, if τ x = c ∧ F x then blockRate BUDGET_SIGN ^ C x else 0) ≤
      (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * f) :
    (𝔼 x : X, if τ x = c then Q x else 0) ≤
      blockRate BUDGET_SIGN ^ b₀ * (A * Y_next + f * v) *
        (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) := by
  let R := blockRate BUDGET_SIGN
  have hR : 0 ≤ R := zero_le_one.trans (blockRate_one _)
  have hRb : 0 ≤ R ^ b₀ := pow_nonneg hR b₀
  have hpt : (𝔼 x : X, if τ x = c then Q x else 0) ≤
      (𝔼 x : X, if τ x = c ∧ S x then R ^ (b₀ + C x) * Y_next else 0) +
      (𝔼 x : X, if τ x = c ∧ F x then R ^ (b₀ + C x) * v else 0) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun x _ => ?_
    by_cases hc : τ x = c
    · simp only [if_pos hc, hc, true_and]
      exact hQ x hc
    · simp [hc]
  have h1 : (𝔼 x : X, if τ x = c ∧ S x then R ^ (b₀ + C x) * Y_next else 0) =
      R ^ b₀ * Y_next * (𝔼 x : X, if τ x = c ∧ S x then R ^ C x else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    by_cases h : τ x = c ∧ S x
    · simp only [if_pos h, pow_add]; ring
    · simp [h]
  have h2 : (𝔼 x : X, if τ x = c ∧ F x then R ^ (b₀ + C x) * v else 0) =
      R ^ b₀ * v * (𝔼 x : X, if τ x = c ∧ F x then R ^ C x else 0) := by
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => ?_
    by_cases h : τ x = c ∧ F x
    · simp only [if_pos h, pow_add]; ring
    · simp [h]
  have h1_le : R ^ b₀ * Y_next * (𝔼 x : X, if τ x = c ∧ S x then R ^ C x else 0) ≤
      R ^ b₀ * Y_next * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * A) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hRb hY)
  have h2_le : R ^ b₀ * v * (𝔼 x : X, if τ x = c ∧ F x then R ^ C x else 0) ≤
      R ^ b₀ * v * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * f) :=
    mul_le_mul_of_nonneg_left hF (mul_nonneg hRb hv)
  calc
    (𝔼 x : X, if τ x = c then Q x else 0)
        ≤ _ := hpt
    _ = R ^ b₀ * Y_next * (𝔼 x : X, if τ x = c ∧ S x then R ^ C x else 0) +
        R ^ b₀ * v * (𝔼 x : X, if τ x = c ∧ F x then R ^ C x else 0) := by rw [h1, h2]
    _ ≤ R ^ b₀ * Y_next * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * A) +
        R ^ b₀ * v * ((𝔼 x : X, if τ x = c then (1 : ℝ) else 0) * f) :=
        add_le_add h1_le h2_le
    _ = R ^ b₀ * (A * Y_next + f * v) * (𝔼 x : X, if τ x = c then (1 : ℝ) else 0) := by ring

/-- Four-stage recurrence values `Y 0` (output), `Y 1` (owner), `Y 2` (HT0), `Y 3` (HT1), `Y 4` (HT2). -/
def stageRec (A f : Fin 4 → ℝ) (Y_out v : ℝ) : ℕ → ℝ
  | 0 => Y_out
  | k + 1 =>
    if hk : k < 4 then A ⟨k, hk⟩ * stageRec A f Y_out v k + f ⟨k, hk⟩ * v
    else Y_out

theorem stageRec_nonneg (A f : Fin 4 → ℝ) (Y_out v : ℝ)
    (hA : ∀ k, 0 ≤ A k) (hf : ∀ k, 0 ≤ f k) (hY : 0 ≤ Y_out) (hv : 0 ≤ v) :
    ∀ k, 0 ≤ stageRec A f Y_out v k := by
  intro k
  induction k with
  | zero => exact hY
  | succ k ih =>
    unfold stageRec
    split_ifs with hk
    · exact add_nonneg (mul_nonneg (hA ⟨k, hk⟩) ih) (mul_nonneg (hf ⟨k, hk⟩) hv)
    · exact hY

/-! ## 3. Width-affine averaging and `6/5` cap (`7.8.5.5`, `SignerReplayPrice2752.md` §3) -/

/-- Exact `ρ`-mean of an affine function `Y(z) = s * z + u`. -/
theorem width_affine_mean {W : Type} [Fintype W] (ρ z : W → ℝ) (s u : ℝ)
    (hρ : (∑ w : W, ρ w) = 1) :
    (∑ w : W, ρ w * (s * z w + u)) = s * (∑ w : W, ρ w * z w) + u := by
  have h1 : (∑ w : W, ρ w * (s * z w + u)) =
      s * (∑ w : W, ρ w * z w) + u * (∑ w : W, ρ w) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, hρ, mul_one]

/-- If `z w ≤ (6 / 5) * z̄`, then `s * z w + u ≤ (6 / 5) * (s * z̄ + u)` for `0 ≤ s, u`. -/
theorem width_affine_cap (z_w z_bar s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hz : z_w ≤ (6 / 5 : ℝ) * z_bar) :
    s * z_w + u ≤ (6 / 5 : ℝ) * (s * z_bar + u) := by
  have h1 : s * z_w ≤ s * ((6 / 5 : ℝ) * z_bar) := mul_le_mul_of_nonneg_left hz hs
  linarith

/-! ## 4. Concrete `sheetInner` accounts (`7.8.5.3–4`, `SignerReplayPrice2752.md` §4) -/

/-- Concrete inner accounts defined directly from `weight`, `p.owner`, `p.gain`, and `p.loss`
(`SignerReplayPrice2752.md` §4, `7.8.5.3`, `7.8.5.4`). -/
def sheetInner {X : Type} [Fintype X] (p : Sheet)
    (fee : ℕ → X → ℕ) (live : ℕ → X → Option Level) (i : ℕ) (j : Level) : Fin 3 → ℝ
  | ⟨0, _⟩ =>
      (𝔼 x : X, if live i x = some j then blockRate BUDGET_SIGN ^ fee i x else 0) * p.owner j
  | ⟨1, _⟩ =>
      let w := 𝔼 x : X, if live i x = some j then blockRate BUDGET_SIGN ^ fee i x else 0
      p.gain 0 * (w * p.owner j) + w * p.loss 0 j
  | ⟨2, _⟩ =>
      let w := 𝔼 x : X, if live i x = some j then blockRate BUDGET_SIGN ^ fee i x else 0
      p.gain 1 * (p.gain 0 * (w * p.owner j) + w * p.loss 0 j) + w * p.loss 1 j

theorem ownerCost_sheetInner {X : Type} [Fintype X] (p : Sheet)
    (fee : ℕ → X → ℕ) (live : ℕ → X → Option Level) (kind : ℕ → X → Kind) :
    OwnerCost p ⟨fee, live, kind, sheetInner p fee live⟩ :=
  fun _ _ _ => le_rfl

/-- `StageLaws.ht0` holds by reflexivity for `sheetInner` (`7.8.5.3`). -/
theorem ht0_sheetInner {X : Type} [Fintype X] (p : Sheet)
    (fee : ℕ → X → ℕ) (live : ℕ → X → Option Level) (kind : ℕ → X → Kind)
    (i : ℕ) (_ : i < 2^25) (j : Level) :
    let t : Trace X := ⟨fee, live, kind, sheetInner p fee live⟩
    t.inner i j 1 ≤ p.gain 0 * t.inner i j 0 + weight t i j * p.loss 0 j :=
  le_rfl

/-- `StageLaws.ht1` holds by reflexivity for `sheetInner` (`7.8.5.4`). -/
theorem ht1_sheetInner {X : Type} [Fintype X] (p : Sheet)
    (fee : ℕ → X → ℕ) (live : ℕ → X → Option Level) (kind : ℕ → X → Kind)
    (i : ℕ) (_ : i < 2^25) (j : Level) :
    let t : Trace X := ⟨fee, live, kind, sheetInner p fee live⟩
    t.inner i j 2 ≤ p.gain 1 * t.inner i j 1 + weight t i j * p.loss 1 j :=
  le_rfl

/-! ## 5. Unread-scan skip bound (`7.8.5.2`) using `fiber_skip_le` and `PhysSelect.nums.1` -/

/-- Proves `part p t i j .skip ≤ weight t i j * p.skip j` on `D → BitVec 256` from the unread
scan coordinate `q₀ : D` via `fiber_skip_le` and `PhysSelect.nums.1` (`7.8.5.2`). -/
theorem skip_of_unread {D : Finset Query} {T : Type} [Fintype T]
    (p : Sheet) (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T) (q₀ : T → D) (b₀ : T → ℕ)
    (mark : T → Mark) (fs : T → History Place) (u : ℝ)
    (hu : blockRate BUDGET_SIGN ≤ u) (hv1 : 1 ≤ p.value j)
    (hinv : ∀ c h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c)
    (hlive : ∀ c h, τ h = c →
      t.live i h = some j → (fs c).length = j.val ∧ t.fee i h = b₀ c)
    (hskip_kind : ∀ c h, τ h = c → t.live i h = some j → t.kind i h = .skip →
      Uniform2752.PhysSelect.kind (mark c) (fs c) (h (q₀ c)) = .skip ∧
      t.fee (i + 1) h ≤ b₀ c + 1 ∧
      (t.live (i + 1) h = none ∨ t.live (i + 1) h = some j))
    (hskip_const : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) → ∀ h, τ h = c → t.live i h = some j)
    (hbound : u * ((1 - acceptance + acceptance * (j.val : ℚ) / 360 : ℚ) : ℝ) * p.value j ≤
      p.skip j) :
    part p t i j .skip ≤ weight t i j * p.skip j := by
  let R := blockRate BUDGET_SIGN
  have hR1 : 1 ≤ R := blockRate_one _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hu0 : 0 ≤ u := hR0.trans hu
  have hv0 : 0 ≤ p.value j := zero_le_one.trans hv1
  refine expect_le_of_fibers τ _ _ (p.skip j) fun c => ?_
  by_cases hne : ∃ h, τ h = c ∧ t.live i h = some j
  · have hall : ∀ h, τ h = c → t.live i h = some j := hskip_const c hne
    obtain ⟨h₀, hc₀, hl₀⟩ := hne
    have hlen : (fs c).length = j.val := (hlive c h₀ hc₀ hl₀).1
    have hpt :
        (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j ∧ t.kind i h = .skip then quote p t (i + 1) h else 0) else 0) ≤
        (R ^ b₀ c * u * p.value j) *
          (𝔼 h : D → BitVec 256,
            if τ h = c ∧ Uniform2752.PhysSelect.kind (mark c) (fs c) (h (q₀ c)) = .skip
            then (1 : ℝ) else 0) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun h _ => ?_
      by_cases hc : τ h = c
      · have hl : t.live i h = some j := hall h hc
        by_cases hk : t.kind i h = .skip
        · obtain ⟨hsk, hfee, hnext⟩ := hskip_kind c h hc hl hk
          simp only [if_pos hc, if_pos (And.intro hl hk), if_pos (And.intro hc hsk), mul_one]
          unfold quote spent
          have hsp : R ^ t.fee (i + 1) h ≤ R ^ b₀ c * u := by
            refine (pow_le_pow_right₀ hR1 hfee).trans ?_
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_left hu (pow_nonneg hR0 _)
          have hval : (t.live (i + 1) h).elim 1 p.value ≤ p.value j := by
            rcases hnext with hnone | hsame
            · rw [hnone]; exact hv1
            · rw [hsame]; exact le_rfl
          exact mul_le_mul hsp hval (by rcases hnext with hnone | hsame <;> simp [hnone, hsame, hv0])
            (mul_nonneg (pow_nonneg hR0 _) hu0)
        · simp only [if_pos hc, if_neg (fun h' => hk h'.2)]
          split_ifs
          · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hu0) hv0) zero_le_one
          · exact le_rfl
      · simp [hc]
    have hfib := fiber_skip_le τ c (q₀ c) (hinv c) (mark c) (fs c)
    have hnum : ((1 - acceptance + (fs c).length * lastMax : ℚ) : ℝ) ≤
        ((1 - acceptance + acceptance * (j.val : ℚ) / 360 : ℚ) : ℝ) := by
      apply Rat.cast_le.mpr
      rw [hlen]
      have h1 := mul_le_mul_of_nonneg_left nums.1 (Nat.cast_nonneg (α := ℚ) j.val)
      linarith
    have hw_eq :
        (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j then spent t i h else 0) else 0) =
        R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun h _ => ?_
      by_cases hc : τ h = c
      · have hl := hall h hc
        have hf := (hlive c h hc hl).2
        simp only [if_pos hc, if_pos hl, spent, hf, mul_one]
      · simp [hc]
    have hprob0 : 0 ≤ 𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0 :=
      Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
    have hcomb := hpt.trans (mul_le_mul_of_nonneg_left (hfib.trans
      (mul_le_mul_of_nonneg_left hnum hprob0))
      (mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hu0) hv0))
    rw [hw_eq]
    calc
      _ ≤ R ^ b₀ c * u * p.value j *
          ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
            ((1 - acceptance + acceptance * (j.val : ℚ) / 360 : ℚ) : ℝ)) := hcomb
      _ = (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) *
          (u * ((1 - acceptance + acceptance * (j.val : ℚ) / 360 : ℚ) : ℝ) * p.value j) := by ring
      _ ≤ (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) * p.skip j :=
          mul_le_mul_of_nonneg_left hbound (mul_nonneg (pow_nonneg hR0 _) hprob0)
  · push_neg at hne
    have hz1 : (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .skip then quote p t (i + 1) h else 0) else 0) = 0 :=
      Finset.expect_eq_zero fun h _ => by
        by_cases hc : τ h = c
        · simp [hc, hne h hc]
        · simp [hc]
    have hz2 : (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j then spent t i h else 0) else 0) = 0 :=
      Finset.expect_eq_zero fun h _ => by
        by_cases hc : τ h = c
        · simp [hc, hne h hc]
        · simp [hc]
    rw [hz1, hz2, zero_mul]

/-! ## 6. Fresh-stage bound `fresh_of_fibers` (`7.8.5.5`, `SignerReplayPrice2752.md` §3–4) -/

def widthEquiv : Width ≃ Fin 3 where
  toFun
    | .w16 => 0
    | .w32 => 1
    | .w64 => 2
  invFun
    | ⟨0, _⟩ => .w16
    | ⟨1, _⟩ => .w32
    | ⟨2, _⟩ => .w64
  left_inv w := by cases w <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _, hi⟩ <;> try omega; all_goals rfl

scoped instance instFintypeWidth : Fintype Width := Fintype.ofEquiv (Fin 3) widthEquiv.symm

/-- Proves `part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j` from:
* the per-width unread-scan probability bound `fiber_fresh_le` (`Uniform2752.PhysSelect.fresh_le`),
* the conditional 4-stage fresh bound `Y₃(w) = s * z w + u_aff` per width `w : Width` (`7.8.5.5.1–4`),
* exact width-affine averaging (`width_affine_mean`), and
* the sheet relation `u * acceptance * Y₃_bar ≤ p.gain 2 * inner2_scale + p.loss 2 j`. -/
private theorem fresh_of_inhabited_fibers {D : Finset Query} {T : Type} [Fintype T]
    (p : Sheet) (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T) (q₀ : T → D) (b₀ : T → ℕ)
    (mark : T → Mark) (fs : T → History Place)
    (widthOf : (D → BitVec 256) → Width)
    (u s_aff u_aff : ℝ) (z : Width → ℝ)
    (hu0 : 0 ≤ u)
    (hY0 : ∀ w : Width, 0 ≤ s_aff * z w + u_aff)
    (hρ_sum : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ)) = 1)
    (hinv : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
      ∀ h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c)
    (hconst : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) → ∀ h, τ h = c → t.live i h = some j)
    (hfee : ∀ c h, τ h = c → t.live i h = some j → t.fee i h = b₀ c)
    (hfresh_w : ∀ c (w : Width), (∃ h, τ h = c ∧ t.live i h = some j) →
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
         then quote p t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b₀ c * u * (s_aff * z w + u_aff)) *
        (𝔼 h : D → BitVec 256,
          if τ h = c ∧ Uniform2752.PhysSelect.kind (mark c) (fs c) (h (q₀ c)) = .fresh w
          then (1 : ℝ) else 0))
    (hinner : weight t i j * (u * (acceptance : ℝ) *
        (s_aff * (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * z w) + u_aff)) ≤
      p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j) :
    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j := by
  let R := blockRate BUDGET_SIGN
  have hR0 : 0 ≤ R := zero_le_one.trans (blockRate_one _)
  let zBar := ∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * z w
  have hmain : part p t i j .fresh ≤
      weight t i j * (u * (acceptance : ℝ) * (s_aff * zBar + u_aff)) := by
    refine expect_le_of_fibers τ _ _ (u * (acceptance : ℝ) * (s_aff * zBar + u_aff)) fun c => ?_
    by_cases hne : ∃ h, τ h = c ∧ t.live i h = some j
    · have hall := hconst c hne
      have hprob0 : 0 ≤ 𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0 :=
        Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
      have hsplit :
          (𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j ∧ t.kind i h = .fresh then quote p t (i + 1) h else 0) else 0) =
          ∑ w : Width, 𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
             then quote p t (i + 1) h else 0) else 0 := by
        rw [← Finset.expect_sum_comm]
        refine Finset.expect_congr rfl fun h _ => ?_
        by_cases hc : τ h = c
        · simp only [if_pos hc]
          by_cases hlf : t.live i h = some j ∧ t.kind i h = .fresh
          · simp only [if_pos hlf, hlf, true_and]
            rw [Finset.sum_ite_eq' univ (widthOf h) (fun _ => quote p t (i + 1) h),
              if_pos (mem_univ _)]
          · simp [hlf]
        · simp [hc]
      have hw_eq :
          (𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j then spent t i h else 0) else 0) =
          R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) := by
        rw [Finset.mul_expect]
        refine Finset.expect_congr rfl fun h _ => ?_
        by_cases hc : τ h = c
        · have hl := hall h hc
          simp only [if_pos hc, if_pos hl, spent, hfee c h hc hl, mul_one]
        · simp [hc]
      have hsum_le :
          (∑ w : Width, 𝔼 h : D → BitVec 256, if τ h = c then
            (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
             then quote p t (i + 1) h else 0) else 0) ≤
          ∑ w : Width, (R ^ b₀ c * u * (s_aff * z w + u_aff)) *
            ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
              ((acceptance * strict2752.wt (widthIndex w) : ℚ) : ℝ)) := by
        refine Finset.sum_le_sum fun w _ => (hfresh_w c w hne).trans ?_
        exact mul_le_mul_of_nonneg_left
          (fiber_fresh_le τ c (q₀ c) (hinv c hne) (mark c) (fs c) w)
          (mul_nonneg (mul_nonneg (pow_nonneg hR0 _) hu0) (hY0 w))
      have hfactor :
          (∑ w : Width, (R ^ b₀ c * u * (s_aff * z w + u_aff)) *
            ((𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0) *
              ((acceptance * strict2752.wt (widthIndex w) : ℚ) : ℝ))) =
          (R ^ b₀ c * (𝔼 h : D → BitVec 256, if τ h = c then (1 : ℝ) else 0)) *
            (u * (acceptance : ℝ) *
              (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * (s_aff * z w + u_aff))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        push_cast
        ring
      rw [hsplit, hw_eq]
      refine hsum_le.trans ?_
      rw [hfactor, width_affine_mean (fun w => (strict2752.wt (widthIndex w) : ℝ)) z s_aff u_aff hρ_sum]
    · push_neg at hne
      have hz1 : (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j ∧ t.kind i h = .fresh then quote p t (i + 1) h else 0) else 0) = 0 :=
        Finset.expect_eq_zero fun h _ => by
          by_cases hc : τ h = c
          · simp [hc, hne h hc]
          · simp [hc]
      have hz2 : (𝔼 h : D → BitVec 256, if τ h = c then
          (if t.live i h = some j then spent t i h else 0) else 0) = 0 :=
        Finset.expect_eq_zero fun h _ => by
          by_cases hc : τ h = c
          · simp [hc, hne h hc]
          · simp [hc]
      rw [hz1, hz2, zero_mul]
  exact hmain.trans hinner

theorem fresh_of_fibers {D : Finset Query} {T : Type} [Fintype T]
    (p : Sheet) (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T) (q₀ : T → D) (b₀ : T → ℕ)
    (mark : T → Mark) (fs : T → History Place)
    (widthOf : (D → BitVec 256) → Width)
    (u s_aff u_aff : ℝ) (z : Width → ℝ)
    (hu0 : 0 ≤ u)
    (hY0 : ∀ w : Width, 0 ≤ s_aff * z w + u_aff)
    (hρ_sum : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ)) = 1)
    (hinv : ∀ c h a, τ h = c ↔ τ (Function.update h (q₀ c) a) = c)
    (hconst : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) → ∀ h, τ h = c → t.live i h = some j)
    (hfee : ∀ c h, τ h = c → t.live i h = some j → t.fee i h = b₀ c)
    (hfresh_w : ∀ c (w : Width), (∃ h, τ h = c ∧ t.live i h = some j) →
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
         then quote p t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b₀ c * u * (s_aff * z w + u_aff)) *
        (𝔼 h : D → BitVec 256,
          if τ h = c ∧ Uniform2752.PhysSelect.kind (mark c) (fs c) (h (q₀ c)) = .fresh w
          then (1 : ℝ) else 0))
    (hinner : weight t i j * (u * (acceptance : ℝ) *
        (s_aff * (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * z w) + u_aff)) ≤
      p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j) :
    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j :=
  fresh_of_inhabited_fibers p t τ q₀ b₀ mark fs widthOf u s_aff u_aff z
    hu0 hY0 hρ_sum (fun c _ => hinv c) hconst hfee hfresh_w hinner

/-- Price fresh rows using the transcript classes restricted to the current live level. -/
theorem fresh_of_live_fibers {D : Finset Query} {T : Type} [Fintype T]
    (p : Sheet) (t : Trace (D → BitVec 256)) {i : ℕ} {j : Level}
    (τ : (D → BitVec 256) → T) (q₀ : T → D) (b₀ : T → ℕ)
    (mark : T → Mark) (fs : T → History Place)
    (widthOf : (D → BitVec 256) → Width)
    (u s_aff u_aff : ℝ) (z : Width → ℝ)
    (hu0 : 0 ≤ u)
    (hY0 : ∀ w : Width, 0 ≤ s_aff * z w + u_aff)
    (hρ_sum : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ)) = 1)
    (hinv : ∀ c, (∃ h, τ h = c ∧ t.live i h = some j) →
      ∀ h a, (τ h = c ∧ t.live i h = some j) ↔
        (τ (Function.update h (q₀ c) a) = c ∧
          t.live i (Function.update h (q₀ c) a) = some j))
    (hfee : ∀ c h, τ h = c → t.live i h = some j → t.fee i h = b₀ c)
    (hfresh_w : ∀ c (w : Width), (∃ h, τ h = c ∧ t.live i h = some j) →
      (𝔼 h : D → BitVec 256, if τ h = c then
        (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
         then quote p t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b₀ c * u * (s_aff * z w + u_aff)) *
        (𝔼 h : D → BitVec 256,
          if (τ h = c ∧ t.live i h = some j) ∧
            Uniform2752.PhysSelect.kind (mark c) (fs c) (h (q₀ c)) = .fresh w
          then (1 : ℝ) else 0))
    (hinner : weight t i j * (u * (acceptance : ℝ) *
        (s_aff * (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * z w) + u_aff)) ≤
      p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j) :
    part p t i j .fresh ≤ p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j := by
  let activeClass (h : D → BitVec 256) : Option T :=
    if t.live i h = some j then some (τ h) else none
  let fallback := τ (fun _ => 0)
  have classified (h : D → BitVec 256) (c : T) :
      activeClass h = some c ↔ τ h = c ∧ t.live i h = some j := by
    by_cases hl : t.live i h = some j <;> simp [activeClass, hl]
  have codeOf (c : Option T) (h : D → BitVec 256)
      (hc : activeClass h = c) (hl : t.live i h = some j) : c = some (τ h) := by
    simpa only [activeClass, if_pos hl] using hc.symm
  refine fresh_of_inhabited_fibers p t activeClass
    (fun c => q₀ (c.getD fallback)) (fun c => b₀ (c.getD fallback))
    (fun c => mark (c.getD fallback)) (fun c => fs (c.getD fallback))
    widthOf u s_aff u_aff z hu0 hY0 hρ_sum ?_ ?_ ?_ ?_ hinner
  · rintro c ⟨g, hg, hl⟩
    have hc := codeOf c g hg hl
    subst c
    intro h a
    simpa only [Option.getD_some, classified] using hinv (τ g) ⟨g, rfl, hl⟩ h a
  · rintro c ⟨g, hg, hl⟩ h hh
    have hc := codeOf c g hg hl
    subst c
    exact ((classified h _).mp hh).2
  · intro c h hc hl
    have heq := codeOf c h hc hl
    subst c
    exact hfee (τ h) h rfl hl
  · rintro c w ⟨g, hg, hl⟩
    have hc := codeOf c g hg hl
    subst c
    have widthExpect :
        (𝔼 h : D → BitVec 256, if activeClass h = some (τ g) then
          (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
           then quote p t (i + 1) h else 0) else 0) =
        (𝔼 h : D → BitVec 256, if τ h = τ g then
          (if t.live i h = some j ∧ t.kind i h = .fresh ∧ widthOf h = w
           then quote p t (i + 1) h else 0) else 0) := by
      refine Finset.expect_congr rfl fun h _ => ?_
      by_cases live : t.live i h = some j <;> simp [classified, live]
    rw [widthExpect]
    simpa only [Option.getD_some, classified] using hfresh_w (τ g) w ⟨g, rfl, hl⟩

/-! ## 7. Full `StageLaws` assembly (`stageLaws_of_sheet`, `7.8.5`) -/

/-- Assembles `StageLaws p t` for the segment trace with `sheetInner` on `D → BitVec 256`,
wiring `frozen_of_segments`, `skip_of_unread`, `ht0_sheetInner`, `ht1_sheetInner`, and
`fresh_of_fibers`. -/
theorem stageLaws_of_sheet {D : Finset Query} {T : Type} [Fintype T]
    (p : Sheet)
    (fee0 : (D → BitVec 256) → ℕ) (stepFee : ℕ → (D → BitVec 256) → ℕ)
    (live0 : (D → BitVec 256) → Option Level)
    (nextLive : ℕ → (D → BitVec 256) → Level → Option Level)
    (kind : ℕ → (D → BitVec 256) → Kind)
    (τ : ℕ → Level → (D → BitVec 256) → T)
    (q₀ : ℕ → Level → T → D) (b₀ : ℕ → Level → T → ℕ)
    (mark : ℕ → Level → T → Mark) (fs : ℕ → Level → T → History Place)
    (widthOf : ℕ → Level → (D → BitVec 256) → Width)
    (u : ℝ) (s_aff u_aff : ℕ → Level → ℝ) (z : ℕ → Level → Width → ℝ)
    (hu : blockRate BUDGET_SIGN ≤ u)
    (hv1 : ∀ j, 1 ≤ p.value j)
    (hY0 : ∀ i j w, 0 ≤ s_aff i j * z i j w + u_aff i j)
    (hρ_sum : (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ)) = 1)
    (hinv : ∀ i j c h a, τ i j h = c ↔ τ i j (Function.update h (q₀ i j c) a) = c)
    (hconst : ∀ i j c,
      (∃ h, τ i j h = c ∧ segmentLive live0 nextLive i h = some j) →
      ∀ h, τ i j h = c → segmentLive live0 nextLive i h = some j)
    (hlive : ∀ i j c h, τ i j h = c → segmentLive live0 nextLive i h = some j →
      (fs i j c).length = j.val ∧
      segmentFee fee0 stepFee (segmentLive live0 nextLive) i h = b₀ i j c)
    (hskip_kind : ∀ i, i < 2^25 → ∀ j c h, τ i j h = c →
      segmentLive live0 nextLive i h = some j → kind i h = .skip →
      Uniform2752.PhysSelect.kind (mark i j c) (fs i j c) (h (q₀ i j c)) = .skip ∧
      segmentFee fee0 stepFee (segmentLive live0 nextLive) (i + 1) h ≤ b₀ i j c + 1 ∧
      (segmentLive live0 nextLive (i + 1) h = none ∨
       segmentLive live0 nextLive (i + 1) h = some j))
    (hskip_bound : ∀ j,
      u * ((1 - acceptance + acceptance * (j.val : ℚ) / 360 : ℚ) : ℝ) * p.value j ≤ p.skip j)
    (hfresh_w : ∀ i, i < 2^25 → ∀ j c (w : Width),
      (∃ h, τ i j h = c ∧ segmentLive live0 nextLive i h = some j) →
      let live := segmentLive live0 nextLive
      let fee := segmentFee fee0 stepFee live
      let t : Trace (D → BitVec 256) := ⟨fee, live, kind, sheetInner p fee live⟩
      (𝔼 h : D → BitVec 256, if τ i j h = c then
        (if live i h = some j ∧ kind i h = .fresh ∧ widthOf i j h = w
         then quote p t (i + 1) h else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b₀ i j c * u * (s_aff i j * z i j w + u_aff i j)) *
        (𝔼 h : D → BitVec 256,
          if τ i j h = c ∧
            Uniform2752.PhysSelect.kind (mark i j c) (fs i j c) (h (q₀ i j c)) = .fresh w
          then (1 : ℝ) else 0))
    (hinner : ∀ i, i < 2^25 → ∀ j,
      let live := segmentLive live0 nextLive
      let fee := segmentFee fee0 stepFee live
      let t : Trace (D → BitVec 256) := ⟨fee, live, kind, sheetInner p fee live⟩
      weight t i j * (u * (acceptance : ℝ) *
        (s_aff i j * (∑ w : Width, (strict2752.wt (widthIndex w) : ℝ) * z i j w) + u_aff i j)) ≤
      p.gain 2 * t.inner i j 2 + weight t i j * p.loss 2 j) :
    let live := segmentLive live0 nextLive
    let fee := segmentFee fee0 stepFee live
    StageLaws p ⟨fee, live, kind, sheetInner p fee live⟩ where
  frozen i _ x hnone := frozen_of_segments p fee0 stepFee live0 nextLive kind
    (sheetInner p (segmentFee fee0 stepFee (segmentLive live0 nextLive))
      (segmentLive live0 nextLive)) i x hnone
  skip i hi j := skip_of_unread p _ (τ i j) (q₀ i j) (b₀ i j) (mark i j) (fs i j) u
    hu (hv1 j) (hinv i j) (hlive i j) (hskip_kind i hi j) (hconst i j) (hskip_bound j)
  ht0 i hi j := ht0_sheetInner p _ _ _ i hi j
  ht1 i hi j := ht1_sheetInner p _ _ _ i hi j
  ht2 i hi j := fresh_of_fibers p _ (τ i j) (q₀ i j) (b₀ i j) (mark i j) (fs i j)
    (widthOf i j) u (s_aff i j) (u_aff i j) (z i j)
    ((zero_le_one.trans (blockRate_one _)).trans hu)
    (hY0 i j) hρ_sum (hinv i j) (hconst i j)
    (fun c h hc hl => (hlive i j c h hc hl).2) (hfresh_w i hi j) (hinner i hi j)

#print axioms expect_partition
#print axioms expect_le_of_fibers
#print axioms stage_recurrence_fiber
#print axioms stageRec_nonneg
#print axioms width_affine_mean
#print axioms width_affine_cap
#print axioms ownerCost_sheetInner
#print axioms ht0_sheetInner
#print axioms ht1_sheetInner
#print axioms skip_of_unread
#print axioms fresh_of_fibers
#print axioms fresh_of_live_fibers
#print axioms stageLaws_of_sheet

end
end Alias29.U2752.LogCap.Price
