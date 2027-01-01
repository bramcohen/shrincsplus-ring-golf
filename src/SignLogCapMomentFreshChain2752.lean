import SignLogCapMomentChain2752
import SignLogCapMomentOwnerCouple2752

/-! # Concrete 4-Stage Fresh Chain (`s = 3..0`) via `Chain.hit_chain` (`CERT.3.2.6`)

Instantiates `opus-d1`'s generic `Chain.hit_chain` (`SignLogCapMomentChain2752`) at `N = 4`
(stages `0 = HT2`, `1 = HT1`, `2 = HT0`, `3 = Owner`, corresponding to `s = 3` down to `0`)
against `opus-d1`'s keyed `TraceData` (`keyView` + `transcriptBefore`):
* **§1 (`freshBackA`, `freshBackF`, `back_fresh_eq_y3`)**: exact identity proving that
  `Chain.back 4 (freshBackA w) (freshBackF w) (nextValAt quotes15 j) (priceQ 154) 0` equals
  `(y3AtWidthQ j w : ℝ) = (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)`.
* **§2 (`runAtCap`, `keyedObs`, `keyedObs_det`, `keyedObs_mono`)**: proves the `hdet` and
  `hmono` observation hypotheses of `Chain.hit_chain` unconditionally (from `hcov`) for
  `(keyView top (m, g), transcriptBefore s sk m (min T CYCLE_LIMIT) g)`.
* **§3 (`fresh_hit_chain_s3`)**: instantiates `Chain.hit_chain` at `N = 4` on concrete
  first-hitting stage-end times `Chain.stageEnd` and keyed stage classes `Chain.stageObs`.
-/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.SignSheet15 (priceQ widthBlocks stageA stageF quotes15 nextValAt rate15)
open Uniform2754.Calls (Width)
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
open Classical

/-! ## 1. 4-stage fresh backward coefficients (`N = 4`, `s = 3..0`) -/

/-- Pass multipliers for the 4 fresh stages (`0 = HT2`, `1 = HT1`, `2 = HT0`, `3 = Owner`). -/
def freshBackA (w : Width) : ℕ → ℝ
  | 0 => (stageA 3 : ℝ)
  | 1 => (stageA 2 : ℝ)
  | 2 => (stageA 1 : ℝ)
  | 3 => (ownerA0AtQ w : ℝ)
  | _ => 0

/-- Failure multipliers for the 4 fresh stages (`0 = HT2`, `1 = HT1`, `2 = HT0`, `3 = Owner`). -/
def freshBackF (w : Width) : ℕ → ℝ
  | 0 => (stageF 3 : ℝ)
  | 1 => (stageF 2 : ℝ)
  | 2 => (stageF 1 : ℝ)
  | 3 => (ownerF0AtQ w : ℝ)
  | _ => 0

theorem freshBackA_nonneg (w : Width) (n : ℕ) : 0 ≤ freshBackA w n := by
  have hq3 : (0 : ℚ) ≤ stageA 3 := by decide +kernel
  have hq2 : (0 : ℚ) ≤ stageA 2 := by decide +kernel
  have hq1 : (0 : ℚ) ≤ stageA 1 := by decide +kernel
  have hq0 : ∀ u : Fin 3, (0 : ℚ) ≤ priceQ (widthBlocks u) * ownerCoeffA0Q := by decide +kernel
  match n with
  | 0 => exact_mod_cast hq3
  | 1 => exact_mod_cast hq2
  | 2 => exact_mod_cast hq1
  | 3 => unfold freshBackA ownerA0AtQ; exact_mod_cast hq0 (widthIndex w)
  | _ + 4 => exact le_rfl

theorem freshBackF_nonneg (w : Width) (n : ℕ) : 0 ≤ freshBackF w n := by
  have hq3 : (0 : ℚ) ≤ stageF 3 := by decide +kernel
  have hq2 : (0 : ℚ) ≤ stageF 2 := by decide +kernel
  have hq1 : (0 : ℚ) ≤ stageF 1 := by decide +kernel
  have hq0 : ∀ u : Fin 3, (0 : ℚ) ≤ priceQ (widthBlocks u) * ownerCoeffF0Q := by decide +kernel
  match n with
  | 0 => exact_mod_cast hq3
  | 1 => exact_mod_cast hq2
  | 2 => exact_mod_cast hq1
  | 3 => unfold freshBackF ownerF0AtQ; exact_mod_cast hq0 (widthIndex w)
  | _ + 4 => exact le_rfl

private theorem nextValAt_nonneg (j : Level) : (0 : ℝ) ≤ (nextValAt quotes15 j : ℝ) := by
  have hq : ∀ l : Fin 15, (0 : ℚ) ≤ nextValAt quotes15 l := by decide +kernel
  exact_mod_cast hq j

private theorem priceQ_154_nonneg : (0 : ℝ) ≤ (priceQ 154 : ℝ) := by
  have hq : (0 : ℚ) ≤ priceQ 154 := by decide +kernel
  exact_mod_cast hq

/-- Exact match between `Chain.back 4 (freshBackA w) (freshBackF w)` and `y3AtWidthQ j w`. -/
theorem back_fresh_eq_y3 (j : Level) (w : Width) :
    Chain.back 4 (freshBackA w) (freshBackF w) (nextValAt quotes15 j : ℝ) (priceQ 154 : ℝ) 0 =
      (y3AtWidthQ j w : ℝ) := by
  rw [Chain.back_lt (by omega : 0 < 4),
      Chain.back_lt (by omega : 1 < 4),
      Chain.back_lt (by omega : 2 < 4),
      Chain.back_lt (by omega : 3 < 4),
      Chain.back_ge (by omega : ¬ 4 < 4)]
  unfold freshBackA freshBackF y3AtWidthQ y2AtWidthQ y1AtWidthQ y0AtWidthQ
  push_cast
  ring

/-! ## 2. Keyed capped-run observation (`hdet` & `hmono` for `Chain.hit_chain`) -/

variable {D : Finset Query}

/-- Sign run capped at `CYCLE_LIMIT`. -/
def runAtCap (s : Submission) (sk : SecretKey) (m : Message) (g : D → BitVec 256) (n : ℕ) :
    Riscv.Execution :=
  runAt s sk (m, g) (min n CYCLE_LIMIT)

/-- Keyed prefix observation at time `T`: reveals both `keyView top (m, g)` and the sign-run
transcript `transcriptBefore s sk m (min T CYCLE_LIMIT) g`. -/
def keyedObs {α : Type} (s : Submission) (sk : SecretKey) (top : OracleComp HashSpec α)
    (m : Message) (T : ℕ) (g : D → BitVec 256) : Tr D × Tr D :=
  (keyView top (m, g), transcriptBefore s sk m (min T CYCLE_LIMIT) g)

private theorem agree_of_transcriptBefore_eq (s : Submission) (sk : SecretKey) (m : Message)
    (n : ℕ) (g₁ g₂ : D → BitVec 256)
    (heq : transcriptBefore s sk m n g₁ = transcriptBefore s sk m n g₂) :
    ∀ (q : D), (q : Query) ∈ readBefore s sk m n g₁ → g₂ q = g₁ q := by
  intro q hq
  have hval := congrFun heq q
  unfold transcriptBefore at hval
  simp only [hq, ↓reduceIte] at hval
  split_ifs at hval with hq2
  · exact (Option.some.inj hval).symm
  · cases hval

/-- `hdet` for `Chain.hit_chain`: equal `keyedObs` at time `T` fixes `runAtCap` at all `k ≤ T`. -/
theorem keyedObs_det {α : Type} (s : Submission) (sk : SecretKey) (top : OracleComp HashSpec α)
    (m : Message)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (T : ℕ) (g₁ g₂ : D → BitVec 256)
    (heq : keyedObs s sk top m T g₁ = keyedObs s sk top m T g₂)
    (k : ℕ) (hk : k ≤ T) :
    runAtCap s sk m g₁ k = runAtCap s sk m g₂ k := by
  have htr : transcriptBefore s sk m (min T CYCLE_LIMIT) g₁ =
      transcriptBefore s sk m (min T CYCLE_LIMIT) g₂ := congrArg Prod.snd heq
  have hagree := agree_of_transcriptBefore_eq s sk m (min T CYCLE_LIMIT) g₁ g₂ htr
  have hrr := runAt_and_readBefore_eq_of_agree s sk m
    (hcov (min T CYCLE_LIMIT) g₁ (Nat.min_le_right T CYCLE_LIMIT))
    hagree (Nat.min_le_min_right CYCLE_LIMIT hk)
  exact hrr.1.symm

/-- `hmono` for `Chain.hit_chain`: `keyedObs` refines monotonically in `T`. -/
theorem keyedObs_mono {α : Type} (s : Submission) (sk : SecretKey) (top : OracleComp HashSpec α)
    (m : Message)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (T T' : ℕ) (g₁ g₂ : D → BitVec 256) (hTT : T ≤ T')
    (heq : keyedObs s sk top m T' g₁ = keyedObs s sk top m T' g₂) :
    keyedObs s sk top m T g₁ = keyedObs s sk top m T g₂ := by
  have hkv : keyView top (m, g₁) = keyView top (m, g₂) := congrArg Prod.fst heq
  have htr : transcriptBefore s sk m (min T' CYCLE_LIMIT) g₁ =
      transcriptBefore s sk m (min T' CYCLE_LIMIT) g₂ := congrArg Prod.snd heq
  have hagree := agree_of_transcriptBefore_eq s sk m (min T' CYCLE_LIMIT) g₁ g₂ htr
  have hmin : min T CYCLE_LIMIT ≤ min T' CYCLE_LIMIT := Nat.min_le_min_right CYCLE_LIMIT hTT
  have hrr := runAt_and_readBefore_eq_of_agree s sk m
    (hcov (min T' CYCLE_LIMIT) g₁ (Nat.min_le_right T' CYCLE_LIMIT))
    hagree hmin
  refine Prod.ext hkv ?_
  funext q
  unfold transcriptBefore
  rw [hrr.2]
  by_cases hq : (q : Query) ∈ readBefore s sk m (min T CYCLE_LIMIT) g₁
  · rw [if_pos hq, if_pos hq]
    have hq' := readBefore_subset_of_le s sk m hmin g₁ q hq
    exact congrArg some (hagree q hq').symm
  · rw [if_neg hq, if_neg hq]

/-! ## 3. Concrete 4-stage `hit_chain` instantiation at `s = 3` (`N = 4`) -/

/-- **Concrete 4-stage fresh chain (`s = 3..0`)**: instantiates `Chain.hit_chain` at `N = 4`
on concrete first-hitting stage ends `Chain.stageEnd (runAtCap s sk m) e0 Stop` and keyed
stage classes `Chain.stageObs (runAtCap s sk m) (keyedObs s sk top m) e0 Stop`, discharging
`hR`, `hv`, `hY`, `hA`, `hf`, `hdet`, `hmono` and identifying `Chain.back 4 ... 0` with
`(y3AtWidthQ j w : ℝ) = (rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)`. -/
theorem fresh_hit_chain_s3 {α : Type} (s : Submission) (sk : SecretKey)
    (top : OracleComp HashSpec α) (m : Message) (j : Level) (w : Width)
    (hcov : ∀ n g, n ≤ CYCLE_LIMIT → ∀ q ∈ readBefore s sk m n g, q ∈ D)
    (e0 : (D → BitVec 256) → ℕ)
    (Stop Pass Fail : ℕ → ℕ → Riscv.Execution → Prop)
    (r0 : ℕ → Riscv.Execution → Prop)
    (Q : ℕ → (D → BitVec 256) → ℝ)
    (hstep : ∀ n, n < 4 → ∀ g,
      r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
        (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)) →
      (∀ k, k < n → Pass k (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)
        (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g))) →
      Q n g ≤
        (if Pass n (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g))
          then blockRate BUDGET_SIGN ^
            ((runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)).compressions -
             (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop n g)).compressions) *
            Q (n + 1) g
          else 0) +
        (if Fail n (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g))
          then blockRate BUDGET_SIGN ^
            ((runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)).compressions -
             (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop n g)).compressions) *
            (nextValAt quotes15 j : ℝ)
          else 0))
    (hS : ∀ n, n < 4 → ∀ c,
      (𝔼 g : D → BitVec 256,
        if Chain.stageObs (runAtCap s sk m) (keyedObs s sk top m) e0 Stop n g = c ∧
          (r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)) ∧
           ∀ k, k < n → Pass k (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g))) ∧
          Pass n (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g))
        then blockRate BUDGET_SIGN ^
          ((runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)).compressions -
           (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop n g)).compressions)
        else 0) ≤
      freshBackA w n *
        (𝔼 g : D → BitVec 256,
          if Chain.stageObs (runAtCap s sk m) (keyedObs s sk top m) e0 Stop n g = c ∧
            (r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
              (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)) ∧
             ∀ k, k < n → Pass k (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)
              (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)))
          then (1 : ℝ) else 0))
    (hF : ∀ n, n < 4 → ∀ c,
      (𝔼 g : D → BitVec 256,
        if Chain.stageObs (runAtCap s sk m) (keyedObs s sk top m) e0 Stop n g = c ∧
          (r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)) ∧
           ∀ k, k < n → Pass k (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g))) ∧
          Fail n (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g))
        then blockRate BUDGET_SIGN ^
          ((runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (n + 1) g)).compressions -
           (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop n g)).compressions)
        else 0) ≤
      freshBackF w n *
        (𝔼 g : D → BitVec 256,
          if Chain.stageObs (runAtCap s sk m) (keyedObs s sk top m) e0 Stop n g = c ∧
            (r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
              (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)) ∧
             ∀ k, k < n → Pass k (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)
              (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)))
          then (1 : ℝ) else 0))
    (hend : ∀ g,
      r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
        (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)) →
      (∀ k, k < 4 → Pass k (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g)
        (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop (k + 1) g))) →
      Q 4 g ≤ (priceQ 154 : ℝ)) :
    ∀ c,
      (𝔼 g : D → BitVec 256,
        if Chain.stageObs (runAtCap s sk m) (keyedObs s sk top m) e0 Stop 0 g = c ∧
          r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
            (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g))
        then Q 0 g else 0) ≤
      ((rate15 : ℝ) * (freshSlope j * zWidth w + freshOffset j)) *
        (𝔼 g : D → BitVec 256,
          if Chain.stageObs (runAtCap s sk m) (keyedObs s sk top m) e0 Stop 0 g = c ∧
            r0 (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g)
              (runAtCap s sk m g (Chain.stageEnd (runAtCap s sk m) e0 Stop 0 g))
          then (1 : ℝ) else 0) := by
  have hmain := Chain.hit_chain (run := runAtCap s sk m) (obs := keyedObs s sk top m)
    4 e0 Stop Pass Fail r0 (fun _ ex => ex.compressions) Q
    (blockRate BUDGET_SIGN) (nextValAt quotes15 j : ℝ) (priceQ 154 : ℝ)
    (freshBackA w) (freshBackF w)
    (zero_le_one.trans (blockRate_one _))
    (nextValAt_nonneg j) priceQ_154_nonneg
    (freshBackA_nonneg w) (freshBackF_nonneg w)
    (keyedObs_det s sk top m hcov) (keyedObs_mono s sk top m hcov)
    hstep hS hF hend
  rw [back_fresh_eq_y3 j w, y3AtWidth_eq_aff j w] at hmain
  exact hmain

#print axioms freshBackA_nonneg
#print axioms freshBackF_nonneg
#print axioms back_fresh_eq_y3
#print axioms keyedObs_det
#print axioms keyedObs_mono
#print axioms fresh_hit_chain_s3

end
end Alias29.U2752.LogCap.Price
