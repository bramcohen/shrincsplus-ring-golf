import SignLogCapPotential2752
import SignRetryPrefix2752
import Assembly2752
import HonestPointwise

/-!
Stop-probability consumer of `SignLogCapPotential2752`, generic in the image.

Given a counter process on `(i, j)` (`i` scans spent, `j` failed payments; active while
`Active i j`, i.e. `j < 15` and `i + 2 ^ 21 * j < 2 ^ 25`) whose step from an active state
issues, advances to `(i + 1, j)` with conditional probability at most `u' ≤ u`, or advances
to `(i + 1, j + 1)` with conditional probability at most `v' ≤ v`, we bound the probability
of stopping without issuing by `Phi(0, 0) < 0.0058 * 2 ^ (-395)` using:
- interior drift `u' * Phi(i + 1, j) + v' * Phi(i + 1, j + 1) ≤ Phi(i, j)`, and
- stopping-edge dominance `1 ≤ Phi(i, j)` whenever `¬ Active i j` (including retries that
  jump across the moving scan limit).

Two matching interfaces are provided:
1. Direct probability-monad induction (`runAux`, `run`, `StepRates`, `prob_stop_le_Phi`,
   `prob_stop_zero_lt`) over any lawful `SPMF`/`SetM` evaluation monad `m` (including
   `ProbComp` and `OracleComp spec`), plus `withRandomOracle (run stepH 0 0 s0)` lifting
   for hash-oracle step programs via `QueryCache HashSpec`.
2. Prefix-conditioned `withRandomOracle` and `Submission.run .sign` event bounds matching
   Section 6 of `docs/reduction/Uniform2754WorkerThreeLogTermination2752.md` (`table_event_le_Phi`,
   `table_joint_sign_le_Phi`, `table_joint_sign_lt`, and the `SaltWire` `Env Dom N` counterparts
   `env_event_le_Phi`, `CapSigning.joint`, `CapSigning.joint_lt`, `failures_of_cap_tail`).
-/

namespace Alias29.U2752.SignLogCapStop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752 Alias29.U2752.SignLogCapPotential
open Uniform2752.RetryPrefix (Env initial restore table restore_at restore_outside seen)
open scoped BigOperators ENNReal

set_option autoImplicit false
set_option exponentiation.threshold 5000

/-! ### 0. Strict `ENNReal` tail corollaries of `PhiR 0 0 < 0.0058 * 2 ^ (-395)` -/

/-- Strict `ENNReal` form of `PhiR_zero_lt_zpow`: `ENNReal.ofReal (PhiR 0 0) < 0.0058 / 2 ^ 395`. -/
theorem PhiR_zero_lt_ennreal :
    ENNReal.ofReal (PhiR 0 0) < (58 / 10000 : ENNReal) / 2 ^ 395 := by
  have hrat : (PhiR 0 0 : ℝ) < ((58 / 10000 : ℝ) / (2 : ℝ) ^ 395) := by
    rw [← Phi_cast_real]
    have h0 := (Rat.cast_lt (K := ℝ)).mpr (Phi_zero_le.trans_lt stop_cap_lt_div)
    push_cast at h0
    exact h0
  have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrat
  rw [ENNReal.ofReal_div_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) 395)] at h
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ 395) = (2 : ENNReal) ^ 395 := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc : ENNReal.ofReal (58 / 10000 : ℝ) = (58 / 10000 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [hpow, hc] at h

/-- `(58 / 10000) / 2 ^ 395 < 1 / 2 ^ 395` in `ENNReal`. -/
theorem cap_ennreal_lt_one_div_395 :
    (58 / 10000 : ENNReal) / 2 ^ 395 < (1 : ENNReal) / 2 ^ 395 := by
  have hreal : ((58 / 10000 : ℝ) / (2 : ℝ) ^ 395) < ((1 : ℝ) / (2 : ℝ) ^ 395) :=
    div_lt_div_of_pos_right (by norm_num) (pow_pos (by norm_num : (0 : ℝ) < 2) 395)
  have h := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hreal
  have hpow : ENNReal.ofReal ((2 : ℝ) ^ 395) = (2 : ENNReal) ^ 395 := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hc : ENNReal.ofReal (58 / 10000 : ℝ) = (58 / 10000 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [ENNReal.ofReal_div_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) 395),
    ENNReal.ofReal_div_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) 395),
    hpow, hc, ENNReal.ofReal_one] at h
  exact h

/-- `ENNReal.ofReal (PhiR 0 0) < 1 / 2 ^ 395`. -/
theorem PhiR_zero_lt_one_div_395 :
    ENNReal.ofReal (PhiR 0 0) < (1 : ENNReal) / 2 ^ 395 :=
  PhiR_zero_lt_ennreal.trans cap_ennreal_lt_one_div_395

/-! ### 1. Probability-monad counter-process induction -/

/-- Boolean skip test on `Decision S`. -/
def isSkipB {S : Type} : Decision S → Bool
  | .skip _ => true
  | _ => false

/-- Boolean retry test on `Decision S`. -/
def isRetryB {S : Type} : Decision S → Bool
  | .retry _ => true
  | _ => false

theorem isSkip_eq_one_iff {S : Type} (d : Decision S) :
    isSkip d = 1 ↔ isSkipB d = true := by
  cases d <;> simp [isSkip, isSkipB]

theorem isRetry_eq_one_iff {S : Type} (d : Decision S) :
    isRetry d = 1 ↔ isRetryB d = true := by
  cases d <;> simp [isRetry, isRetryB]

/-- Fuel-indexed monadic counter process on `(i, j, s)`. Returns `true` if the run stops
without issuing and `false` on `.issue`. -/
def runAux {m : Type → Type} [Monad m] {S : Type}
    (step : Nat → Nat → S → m (Decision S)) :
    Nat → Nat → Nat → S → m Bool
  | 0, _, _, _ => pure true
  | fuel + 1, i, j, s =>
    if Active i j then
      step i j s >>= fun
        | .issue => pure false
        | .skip s' => runAux step fuel (i + 1) j s'
        | .retry s' => runAux step fuel (i + 1) (j + 1) s'
    else
      pure true

/-- Counter process from `(i, j, s)` with exact remaining scan fuel `N - i`.
Whenever `Active i j`, `i < N`, so `N - i` never exhausts before `¬ Active`. -/
def run {m : Type → Type} [Monad m] {S : Type}
    (step : Nat → Nat → S → m (Decision S)) (i j : Nat) (s : S) : m Bool :=
  runAux step (N - i) i j s

theorem run_inactive {m : Type → Type} [Monad m] {S : Type}
    (step : Nat → Nat → S → m (Decision S)) {i j : Nat} (s : S) (hna : ¬ Active i j) :
    run step i j s = pure true := by
  unfold run
  cases N - i with
  | zero => rfl
  | succ fuel => simp [runAux, if_neg hna]

section MonadInduction

variable {m : Type → Type} [Monad m]
  [MonadLiftT m SPMF] [LawfulMonadLiftT m SPMF]
  [MonadLiftT m SetM] [EvalDistCompatible m]

/-- Per-step conditional rate hypotheses on active states `(i, j, s)` satisfying `Inv i j s`:
continuing skip and paid-retry choices (including those whose successor hits a limit) have
probabilities at most `u'` and `v'`, and active successors in `support (step i j s)` preserve `Inv`. -/
structure StepRates {S : Type} (Inv : Nat → Nat → S → Prop)
    (step : Nat → Nat → S → m (Decision S)) (u' v' : ℚ) : Prop where
  skip_le : ∀ i j s, Active i j → Inv i j s →
    Pr[fun d => isSkipB d = true | step i j s] ≤ ENNReal.ofReal (u' : ℝ)
  retry_le : ∀ i j s, Active i j → Inv i j s →
    Pr[fun d => isRetryB d = true | step i j s] ≤ ENNReal.ofReal (v' : ℝ)
  skip_inv : ∀ i j s s', Active i j → Inv i j s →
    Decision.skip s' ∈ support (step i j s) → Active (i + 1) j → Inv (i + 1) j s'
  retry_inv : ∀ i j s s', Active i j → Inv i j s →
    Decision.retry s' ∈ support (step i j s) → Active (i + 1) (j + 1) → Inv (i + 1) (j + 1) s'

omit [Monad m] [LawfulMonadLiftT m SPMF] [EvalDistCompatible m] in
/-- Equivalent constructor phrased directly with `isSkip d = 1` and `isRetry d = 1`. -/
theorem StepRates.of_real_ind {S : Type} {Inv : Nat → Nat → S → Prop}
    {step : Nat → Nat → S → m (Decision S)} {u' v' : ℚ}
    (hskip : ∀ i j s, Active i j → Inv i j s →
      Pr[fun d => isSkip d = 1 | step i j s] ≤ ENNReal.ofReal (u' : ℝ))
    (hretry : ∀ i j s, Active i j → Inv i j s →
      Pr[fun d => isRetry d = 1 | step i j s] ≤ ENNReal.ofReal (v' : ℝ))
    (hsinv : ∀ i j s s', Active i j → Inv i j s →
      Decision.skip s' ∈ support (step i j s) → Active (i + 1) j → Inv (i + 1) j s')
    (hrinv : ∀ i j s s', Active i j → Inv i j s →
      Decision.retry s' ∈ support (step i j s) → Active (i + 1) (j + 1) → Inv (i + 1) (j + 1) s') :
    StepRates Inv step u' v' where
  skip_le i j s ha hi := by
    have heq : (fun d : Decision S => isSkipB d = true) = (fun d => isSkip d = 1) := by
      funext d; exact propext (isSkip_eq_one_iff d).symm
    rw [heq]
    exact hskip i j s ha hi
  retry_le i j s ha hi := by
    have heq : (fun d : Decision S => isRetryB d = true) = (fun d => isRetry d = 1) := by
      funext d; exact propext (isRetry_eq_one_iff d).symm
    rw [heq]
    exact hretry i j s ha hi
  skip_inv := hsinv
  retry_inv := hrinv

private theorem drift_ennreal {u' v' : ℚ} (hu : u' ≤ u) (hv : v' ≤ v) (i j : Nat) :
    ENNReal.ofReal (u' : ℝ) * ENNReal.ofReal (PhiR (i + 1) j) +
      ENNReal.ofReal (v' : ℝ) * ENNReal.ofReal (PhiR (i + 1) (j + 1)) ≤
      ENNReal.ofReal (PhiR i j) := by
  let u1 : ℚ := max u' 0
  let v1 : ℚ := max v' 0
  have hu0 : (0 : ℚ) ≤ u1 := le_max_right _ _
  have hv0 : (0 : ℚ) ≤ v1 := le_max_right _ _
  have hu1 : u1 ≤ u := max_le hu (by unfold u; norm_num)
  have hv1 : v1 ≤ v := max_le hv (by unfold v; norm_num)
  have hof_u : ENNReal.ofReal (u' : ℝ) ≤ ENNReal.ofReal (u1 : ℝ) :=
    ENNReal.ofReal_le_ofReal (by exact_mod_cast le_max_left u' 0)
  have hof_v : ENNReal.ofReal (v' : ℝ) ≤ ENNReal.ofReal (v1 : ℝ) :=
    ENNReal.ofReal_le_ofReal (by exact_mod_cast le_max_left v' 0)
  have hmul_u : ENNReal.ofReal (u1 : ℝ) * ENNReal.ofReal (PhiR (i + 1) j) =
      ENNReal.ofReal ((u1 : ℝ) * PhiR (i + 1) j) :=
    (ENNReal.ofReal_mul (by exact_mod_cast hu0)).symm
  have hmul_v : ENNReal.ofReal (v1 : ℝ) * ENNReal.ofReal (PhiR (i + 1) (j + 1)) =
      ENNReal.ofReal ((v1 : ℝ) * PhiR (i + 1) (j + 1)) :=
    (ENNReal.ofReal_mul (by exact_mod_cast hv0)).symm
  have hnn1 : (0 : ℝ) ≤ (u1 : ℝ) * PhiR (i + 1) j :=
    mul_nonneg (by exact_mod_cast hu0) (PhiR_nonneg (i + 1) j)
  have hnn2 : (0 : ℝ) ≤ (v1 : ℝ) * PhiR (i + 1) (j + 1) :=
    mul_nonneg (by exact_mod_cast hv0) (PhiR_nonneg (i + 1) (j + 1))
  have hdrift : (u1 : ℝ) * PhiR (i + 1) j + (v1 : ℝ) * PhiR (i + 1) (j + 1) ≤ PhiR i j := by
    have hq := (Rat.cast_le (K := ℝ)).mpr (Phi_step_mono hu1 hv1 i j)
    simpa only [Rat.cast_add, Rat.cast_mul, Phi_cast_real] using hq
  calc
    ENNReal.ofReal (u' : ℝ) * ENNReal.ofReal (PhiR (i + 1) j) +
        ENNReal.ofReal (v' : ℝ) * ENNReal.ofReal (PhiR (i + 1) (j + 1))
      ≤ ENNReal.ofReal (u1 : ℝ) * ENNReal.ofReal (PhiR (i + 1) j) +
          ENNReal.ofReal (v1 : ℝ) * ENNReal.ofReal (PhiR (i + 1) (j + 1)) :=
        add_le_add (mul_le_mul' hof_u le_rfl) (mul_le_mul' hof_v le_rfl)
    _ = ENNReal.ofReal ((u1 : ℝ) * PhiR (i + 1) j + (v1 : ℝ) * PhiR (i + 1) (j + 1)) := by
        rw [hmul_u, hmul_v, ← ENNReal.ofReal_add hnn1 hnn2]
    _ ≤ ENNReal.ofReal (PhiR i j) := ENNReal.ofReal_le_ofReal hdrift

private theorem prob_runAux_le_Phi {S : Type} {Inv : Nat → Nat → S → Prop}
    {step : Nat → Nat → S → m (Decision S)} {u' v' : ℚ}
    (hs : StepRates Inv step u' v') (hu : u' ≤ u) (hv : v' ≤ v) :
    ∀ (fuel i j : Nat) (s : S),
      N - i ≤ fuel →
      (¬ Active i j ∨ Inv i j s) →
      Pr[fun b => b = true | runAux step fuel i j s] ≤ ENNReal.ofReal (PhiR i j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j s hfuel _
    have hna : ¬ Active i j := by
      intro ha
      unfold Active at ha
      omega
    simp only [runAux, probEvent_pure, if_true]
    simpa using ENNReal.ofReal_le_ofReal (PhiR_ge_one_of_not_active hna)
  | succ fuel ih =>
    intro i j s hfuel hinv
    by_cases hact : Active i j
    · have his : Inv i j s := hinv.resolve_left (not_not.mpr hact)
      have hfuel' : N - (i + 1) ≤ fuel := by
        unfold Active at hact
        omega
      simp only [runAux, if_pos hact]
      rw [probEvent_bind_eq_expectedValue]
      let A : ENNReal := ENNReal.ofReal (PhiR (i + 1) j)
      let B : ENNReal := ENNReal.ofReal (PhiR (i + 1) (j + 1))
      let upper : Decision S → ENNReal := fun d =>
        (if isSkipB d = true then 1 else 0) * A +
        (if isRetryB d = true then 1 else 0) * B
      have hpoint : ∀ d ∈ support (step i j s),
          Pr[fun b => b = true |
            match d with
            | .issue => pure false
            | .skip s' => runAux step fuel (i + 1) j s'
            | .retry s' => runAux step fuel (i + 1) (j + 1) s'] ≤ upper d := by
        intro d hd
        cases d with
        | issue =>
          simp [upper, isSkipB, isRetryB]
        | skip s' =>
          have hnext : ¬ Active (i + 1) j ∨ Inv (i + 1) j s' := by
            by_cases ha1 : Active (i + 1) j
            · exact Or.inr (hs.skip_inv i j s s' hact his hd ha1)
            · exact Or.inl ha1
          simpa [upper, isSkipB, isRetryB] using ih (i + 1) j s' hfuel' hnext
        | retry s' =>
          have hnext : ¬ Active (i + 1) (j + 1) ∨ Inv (i + 1) (j + 1) s' := by
            by_cases ha2 : Active (i + 1) (j + 1)
            · exact Or.inr (hs.retry_inv i j s s' hact his hd ha2)
            · exact Or.inl ha2
          simpa [upper, isSkipB, isRetryB] using ih (i + 1) (j + 1) s' hfuel' hnext
      refine (expectedValue_mono_of_support hpoint).trans ?_
      dsimp only [upper]
      rw [expectedValue_add, expectedValue_mul_const, expectedValue_mul_const,
        expectedValue_ite_one, expectedValue_ite_one]
      refine (add_le_add
        (mul_le_mul' (hs.skip_le i j s hact his) le_rfl)
        (mul_le_mul' (hs.retry_le i j s hact his) le_rfl)).trans ?_
      exact drift_ennreal hu hv i j
    · simp only [runAux, if_neg hact, probEvent_pure, if_true]
      simpa using ENNReal.ofReal_le_ofReal (PhiR_ge_one_of_not_active hact)

/-- Probability-monad stop bound at any state `(i, j, s)`:
`Pr[run stops without issuing] ≤ ENNReal.ofReal (PhiR i j)`. -/
theorem prob_stop_le_Phi {S : Type} {Inv : Nat → Nat → S → Prop}
    {step : Nat → Nat → S → m (Decision S)} {u' v' : ℚ}
    (hs : StepRates Inv step u' v') (hu : u' ≤ u) (hv : v' ≤ v)
    {i j : Nat} {s : S} (hinv : ¬ Active i j ∨ Inv i j s) :
    Pr[fun b => b = true | run step i j s] ≤ ENNReal.ofReal (PhiR i j) :=
  prob_runAux_le_Phi hs hu hv (N - i) i j s le_rfl hinv

/-- `Pr[= true | run step i j s]` variant of `prob_stop_le_Phi`. -/
theorem probOutput_stop_le_Phi {S : Type} {Inv : Nat → Nat → S → Prop}
    {step : Nat → Nat → S → m (Decision S)} {u' v' : ℚ}
    (hs : StepRates Inv step u' v') (hu : u' ≤ u) (hv : v' ≤ v)
    {i j : Nat} {s : S} (hinv : ¬ Active i j ∨ Inv i j s) :
    Pr[= true | run step i j s] ≤ ENNReal.ofReal (PhiR i j) := by
  rw [← probEvent_eq_eq_probOutput]
  exact prob_stop_le_Phi hs hu hv hinv

/-- Origin stop-probability bound: `Pr[run step 0 0 s0 = true] ≤ Phi(0, 0) < 0.0058 * 2 ^ (-395)`. -/
theorem prob_stop_zero_lt {S : Type} {Inv : Nat → Nat → S → Prop}
    {step : Nat → Nat → S → m (Decision S)} {u' v' : ℚ}
    (hs : StepRates Inv step u' v') (hu : u' ≤ u) (hv : v' ≤ v)
    {s0 : S} (h0 : Inv 0 0 s0) :
    Pr[fun b => b = true | run step 0 0 s0] ≤ ENNReal.ofReal (PhiR 0 0) ∧
      Pr[fun b => b = true | run step 0 0 s0] < (58 / 10000 : ENNReal) / 2 ^ 395 := by
  have hle := prob_stop_le_Phi hs hu hv (Or.inr h0)
  exact ⟨hle, hle.trans_lt PhiR_zero_lt_ennreal⟩

end MonadInduction

/-! ### 1b. Lazy random-oracle (`OracleComp HashSpec`) counter-process lifting -/

/-- Pair a hash-step `Decision S` with the updated `QueryCache HashSpec`. -/
def liftDecisionCache {S : Type} :
    Decision S × QueryCache HashSpec → Decision (S × QueryCache HashSpec)
  | (.issue, _) => .issue
  | (.skip s', c') => .skip (s', c')
  | (.retry s', c') => .retry (s', c')

/-- One step of `stepH : Nat → Nat → S → OracleComp HashSpec (Decision S)` simulated against
`HashSpec.randomOracle` as a `ProbComp` transition on `S × QueryCache HashSpec`. -/
noncomputable def stepWithCache {S : Type}
    (stepH : Nat → Nat → S → OracleComp HashSpec (Decision S))
    (i j : Nat) (sc : S × QueryCache HashSpec) :
    ProbComp (Decision (S × QueryCache HashSpec)) :=
  liftDecisionCache <$> (simulateQ HashSpec.randomOracle (stepH i j sc.1)).run sc.2

theorem simulateQ_runAux_eq {S : Type}
    (stepH : Nat → Nat → S → OracleComp HashSpec (Decision S)) :
    ∀ (fuel i j : Nat) (s : S) (c : QueryCache HashSpec),
      (simulateQ HashSpec.randomOracle (runAux stepH fuel i j s)).run' c =
        runAux (stepWithCache stepH) fuel i j (s, c) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i j s c
    simp only [runAux, simulateQ_pure]
    change (fun x : Bool × QueryCache HashSpec => x.1) <$> (pure (true, c) : ProbComp _) = pure true
    simp
  | succ fuel ih =>
    intro i j s c
    by_cases hact : Active i j
    · simp only [runAux, if_pos hact, simulateQ_bind, stepWithCache, bind_map_left]
      change (fun x : Bool × QueryCache HashSpec => x.1) <$>
        ((simulateQ HashSpec.randomOracle (stepH i j s)).run c >>= fun p =>
          (simulateQ HashSpec.randomOracle
            (match p.1 with
            | .issue => pure false
            | .skip s' => runAux stepH fuel (i + 1) j s'
            | .retry s' => runAux stepH fuel (i + 1) (j + 1) s')).run p.2) = _
      rw [map_bind]
      refine bind_congr fun p => ?_
      rcases p with ⟨d, c'⟩
      cases d with
      | issue =>
        simp only [liftDecisionCache, simulateQ_pure]
        change (fun x : Bool × QueryCache HashSpec => x.1) <$> (pure (false, c') : ProbComp _) =
          pure false
        simp
      | skip s' =>
        dsimp only [liftDecisionCache]
        exact ih (i + 1) j s' c'
      | retry s' =>
        dsimp only [liftDecisionCache]
        exact ih (i + 1) (j + 1) s' c'
    · simp only [runAux, if_neg hact, simulateQ_pure]
      change (fun x : Bool × QueryCache HashSpec => x.1) <$> (pure (true, c) : ProbComp _) =
        pure true
      simp

/-- Running `run stepH i j s : OracleComp HashSpec Bool` against `withRandomOracle` is equal
in `ProbComp Bool` to `run (stepWithCache stepH) i j (s, ∅)`. -/
theorem withRandomOracle_run_eq {S : Type}
    (stepH : Nat → Nat → S → OracleComp HashSpec (Decision S)) (i j : Nat) (s : S) :
    withRandomOracle (run stepH i j s) = run (stepWithCache stepH) i j (s, ∅) :=
  simulateQ_runAux_eq stepH (N - i) i j s ∅

/-- Stop-probability bound for a hash-oracle counter process `run stepH 0 0 s0` under
`withRandomOracle`, given conditional rates on `S × QueryCache HashSpec`. -/
theorem runHash_stop_zero_lt {S : Type}
    {Inv : Nat → Nat → S × QueryCache HashSpec → Prop}
    {stepH : Nat → Nat → S → OracleComp HashSpec (Decision S)} {u' v' : ℚ}
    (hs : StepRates Inv (stepWithCache stepH) u' v') (hu : u' ≤ u) (hv : v' ≤ v)
    {s0 : S} (h0 : Inv 0 0 (s0, ∅)) :
    Pr[fun b => b = true | withRandomOracle (run stepH 0 0 s0)] ≤ ENNReal.ofReal (PhiR 0 0) ∧
      Pr[fun b => b = true | withRandomOracle (run stepH 0 0 s0)] <
        (58 / 10000 : ENNReal) / 2 ^ 395 := by
  rw [withRandomOracle_run_eq]
  exact prob_stop_zero_lt hs hu hv h0

/-! ### 2. Prefix-conditioned `withRandomOracle` and `Submission.run .sign` bounds (§6) -/

section PrefixRandomOracle

open scoped Classical

attribute [local irreducible] footprint stream seed message index

private theorem stopped_nonneg {S X : Type}
    (step : Nat → Nat → S → X → Decision S) (i j : Nat) (s : S) (x : X) :
    0 ≤ stopped step i j s x := by
  unfold stopped
  split_ifs <;> norm_num

/-- Prefix-conditioned `withRandomOracle` event bound on a finite query table `Dom → BitVec 256`
(Section 6 of `Uniform2754WorkerThreeLogTermination2752.md`). -/
theorem table_event_le_Phi {S α : Type}
    (p : OracleComp HashSpec α) (bad : α → Prop)
    (Dom : Finset Query) (covers : footprint (liftM p : OracleComp World α) ⊆ Dom)
    {a : CapAccess S (Dom → BitVec 256)}
    {step : Nat → Nat → S → (Dom → BitVec 256) → Decision S}
    {u' v' : ℚ} (safe : a.Moves step) (rates : a.Rates step u' v')
    (hu : u' ≤ u) (hv : v' ≤ v)
    (s0 : S) (W0 : (Dom → BitVec 256) → ℝ) (ok : a.Prefix 0 0 s0 W0)
    (bridge : ∀ g : Dom → BitVec 256,
      bad (evalWithAnswerFn (extend Dom ∅ g) p) →
        1 ≤ W0 g ∧ stopped step 0 0 s0 g = 1) :
    Pr[bad | withRandomOracle p] ≤
      ENNReal.ofReal ((𝔼 g : Dom → BitVec 256, W0 g) * PhiR 0 0) := by
  rw [← probEvent_evalSPMF (withRandomOracle p), withRandomOracle_eager p Dom covers,
    probEvent_evalSPMF, probEvent_map, table_probability]
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.expect_le_expect fun g _ => ?_).trans
    (weighted_stopped_le_PhiR safe rates hu hv 0 0 s0 W0 ok)
  dsimp only [Function.comp_apply]
  by_cases hb : bad (evalWithAnswerFn (extend Dom ∅ g) p)
  · obtain ⟨hw, hst⟩ := bridge g hb
    rw [if_pos hb, hst, mul_one]
    exact hw
  · rw [if_neg hb]
    exact mul_nonneg (ok.1 g) (stopped_nonneg step 0 0 s0 g)

/-- Good-key indicator weight on `Dom → BitVec 256`. -/
noncomputable def goodKeyWeight (Dom : Finset Query) (lost : OracleComp HashSpec Bool)
    (g : Dom → BitVec 256) : ℝ :=
  if evalWithAnswerFn (extend Dom ∅ g) lost = false then 1 else 0

private theorem key_projection_local {α : Type} (lost : OracleComp HashSpec Bool)
    (p : OracleComp HashSpec α) :
    Pr[fun z => z.1 = false | withRandomOracle (withKeyEvent lost p)] =
      Pr[fun b => b = false | withRandomOracle lost] := by
  let T := footprint (liftM (withKeyEvent lost p) : OracleComp World _) ∪
    footprint (liftM lost : OracleComp World Bool)
  rw [← probEvent_evalSPMF (withRandomOracle (withKeyEvent lost p)),
    ← probEvent_evalSPMF (withRandomOracle lost),
    withRandomOracle_eager _ T Finset.subset_union_left,
    withRandomOracle_eager _ T Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map]
  simp only [Function.comp_def, withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem goodKeyWeight_mass {α : Type} (Dom : Finset Query)
    (lost : OracleComp HashSpec Bool) (p : OracleComp HashSpec α)
    (covers : footprint (liftM (withKeyEvent lost p) : OracleComp World _) ⊆ Dom) :
    ENNReal.ofReal (𝔼 g : Dom → BitVec 256, goodKeyWeight Dom lost g) =
      Pr[fun b => b = false | withRandomOracle lost] := by
  rw [← key_projection_local lost p,
    ← probEvent_evalSPMF (withRandomOracle (withKeyEvent lost p)),
    withRandomOracle_eager _ Dom covers,
    probEvent_evalSPMF, probEvent_map, table_probability]
  simp only [goodKeyWeight, Function.comp_apply, withKeyEvent,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- Direct-table joint sign-failure bound for `CostBound.joint lost (sub.run .sign (sk, m))`. -/
theorem table_joint_sign_le_Phi {S : Type}
    (sub : Submission) (sk : SecretKey) (m : Message) (lost : OracleComp HashSpec Bool)
    (Dom : Finset Query)
    (covers : footprint (liftM (CostBound.joint lost (sub.run .sign (sk, m))) :
      OracleComp World _) ⊆ Dom)
    {a : CapAccess S (Dom → BitVec 256)}
    {step : Nat → Nat → S → (Dom → BitVec 256) → Decision S}
    {u' v' : ℚ} (safe : a.Moves step) (rates : a.Rates step u' v')
    (hu : u' ≤ u) (hv : v' ≤ v)
    (s0 : S)
    (ready : ∀ g : Dom → BitVec 256,
      evalWithAnswerFn (extend Dom ∅ g) lost = false → a.ready 0 0 s0 g)
    (keep : ∀ g : Dom → BitVec 256,
      evalWithAnswerFn (extend Dom ∅ g) lost = false →
      ∀ g' : Dom → BitVec 256, a.free 0 0 s0 g g' →
        evalWithAnswerFn (extend Dom ∅ g') lost = false)
    (cover : ∀ g : Dom → BitVec 256,
      evalWithAnswerFn (extend Dom ∅ g) lost = false →
      (evalWithAnswerFn (extend Dom ∅ g) (sub.run .sign (sk, m))).output = none →
      stopped step 0 0 s0 g = 1) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] * ENNReal.ofReal (PhiR 0 0) := by
  have hjoint : CostBound.joint lost (sub.run .sign (sk, m)) =
      withKeyEvent lost (sub.run .sign (sk, m)) := rfl
  have hok : a.Prefix 0 0 s0 (goodKeyWeight Dom lost) := by
    constructor
    · intro g; unfold goodKeyWeight; split_ifs <;> norm_num
    · intro g hnz
      have hfalse : evalWithAnswerFn (extend Dom ∅ g) lost = false := by
        by_contra hne
        exact hnz (by simp [goodKeyWeight, hne])
      refine ⟨ready g hfalse, fun g' hfree => ?_⟩
      simp [goodKeyWeight, hfalse, keep g hfalse g' hfree]
  refine (table_event_le_Phi (CostBound.joint lost (sub.run .sign (sk, m)))
    (fun r => r.1 = false ∧ r.2.output = none) Dom covers safe rates hu hv s0
    (goodKeyWeight Dom lost) hok ?_).trans_eq ?_
  · intro g hbad
    rw [hjoint] at hbad
    simp only [withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hbad
    refine ⟨?_, cover g hbad.1 hbad.2⟩
    simp [goodKeyWeight, hbad.1]
  · rw [ENNReal.ofReal_mul' (PhiR_nonneg 0 0), goodKeyWeight_mass Dom lost _ covers]

/-- Strict `< (58 / 10000) / 2 ^ 395` corollary of `table_joint_sign_le_Phi`. -/
theorem table_joint_sign_lt {S : Type}
    (sub : Submission) (sk : SecretKey) (m : Message) (lost : OracleComp HashSpec Bool)
    (Dom : Finset Query)
    (covers : footprint (liftM (CostBound.joint lost (sub.run .sign (sk, m))) :
      OracleComp World _) ⊆ Dom)
    {a : CapAccess S (Dom → BitVec 256)}
    {step : Nat → Nat → S → (Dom → BitVec 256) → Decision S}
    {u' v' : ℚ} (safe : a.Moves step) (rates : a.Rates step u' v')
    (hu : u' ≤ u) (hv : v' ≤ v)
    (s0 : S)
    (ready : ∀ g : Dom → BitVec 256,
      evalWithAnswerFn (extend Dom ∅ g) lost = false → a.ready 0 0 s0 g)
    (keep : ∀ g : Dom → BitVec 256,
      evalWithAnswerFn (extend Dom ∅ g) lost = false →
      ∀ g' : Dom → BitVec 256, a.free 0 0 s0 g g' →
        evalWithAnswerFn (extend Dom ∅ g') lost = false)
    (cover : ∀ g : Dom → BitVec 256,
      evalWithAnswerFn (extend Dom ∅ g) lost = false →
      (evalWithAnswerFn (extend Dom ∅ g) (sub.run .sign (sk, m))).output = none →
      stopped step 0 0 s0 g = 1) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] <
      (58 / 10000 : ENNReal) / 2 ^ 395 := by
  refine (table_joint_sign_le_Phi sub sk m lost Dom covers safe rates hu hv s0
    ready keep cover).trans_lt ?_
  exact (mul_le_of_le_one_left' probEvent_le_one).trans_lt PhiR_zero_lt_ennreal

/-- Alias matching `joint_sign_stop_le_Phi` against `CostBound.joint`. -/
abbrev joint_sign_stop_le_Phi := @table_joint_sign_le_Phi

/-- Alias matching `joint_sign_stop_lt` against `CostBound.joint`. -/
abbrev joint_sign_stop_lt := @table_joint_sign_lt

/-! ### 2b. `SaltWire` `Env Dom N` moving-limit counterpart of `RetryPrefixEvent2752` & `Signing.joint` -/

/-- Moving-limit salt locality: at any active `(i, j)` (so `i < N`), `driver i j fs` depends only
on non-message queries and message-family queries up to index `i`. -/
def CapLocalStep {S : Type} (s : MachineState)
    (driver : Nat → Nat → S → Hash → Decision S) (h : Hash) : Prop :=
  ∀ i j fs, Active i j → ∀ g : Hash,
    (∀ q ∉ Set.range (message s), g q = h q) →
    (∀ r ≤ i, g (index s h r) = h (index s h r)) →
    driver i j fs g = driver i j fs h

/-- Transport `stopped driver` from `h` to any `g` satisfying `Seen s h g N`. -/
theorem cap_replay {S : Type} (s : MachineState)
    (driver : Nat → Nat → S → Hash → Decision S) {h g : Hash}
    (known : Seen s h g N) (loc : CapLocalStep s driver h) (s0 : S) :
    stopped driver 0 0 s0 g = stopped driver 0 0 s0 h := by
  have aux : ∀ fuel i j (fs : S), N - i ≤ fuel →
      runCap driver fuel i j fs g = runCap driver fuel i j fs h := by
    intro fuel
    induction fuel with
    | zero =>
      intro i j fs _
      unfold runCap
      split_ifs <;> rfl
    | succ fuel ih =>
      intro i j fs hfuel
      unfold runCap
      split_ifs with hact
      · have hi_lt : i < N := by unfold Active at hact; omega
        have hstep : driver i j fs g = driver i j fs h :=
          loc i j fs hact g known.outside (fun r hr => known.prior r (by omega))
        rw [hstep]
        cases driver i j fs h with
        | issue => rfl
        | skip fs' => exact ih (i + 1) j fs' (by omega)
        | retry fs' => exact ih (i + 1) (j + 1) fs' (by omega)
      · rfl
  unfold stopped
  rw [aux (N - 0) 0 0 s0 le_rfl]

/-- Evaluate a fixed-hash moving-limit driver on `Env Dom N`. -/
noncomputable def capAttempt {S : Type} (driver : Nat → Nat → S → Hash → Decision S)
    (s : MachineState) (Dom : Finset Query) :
    Nat → Nat → S → Env Dom N → Decision S :=
  fun i j fs x => driver i j fs (table s x)

theorem stopped_capAttempt_eq {S : Type}
    (driver : Nat → Nat → S → Hash → Decision S) (s : MachineState)
    (Dom : Finset Query) (i j : Nat) (fs : S) (x : Env Dom N) :
    stopped (capAttempt driver s Dom) i j fs x = stopped driver i j fs (table s x) := by
  have aux : ∀ fuel i' j' (fs' : S),
      runCap (capAttempt driver s Dom) fuel i' j' fs' x =
        runCap driver fuel i' j' fs' (table s x) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i' j' fs'
      unfold runCap
      split_ifs <;> rfl
    | succ fuel ih =>
      intro i' j' fs'
      unfold runCap
      split_ifs with hact
      · unfold capAttempt
        cases driver i' j' fs' (table s x) with
        | issue => rfl
        | skip fs1 => exact ih (i' + 1) j' fs1
        | retry fs2 => exact ih (i' + 1) (j' + 1) fs2
      · rfl
  unfold stopped
  rw [aux (N - i) i j fs]

/-- `Env Dom N` tape-split `withRandomOracle` event bound (moving-limit counterpart of
`Uniform2752.RetryPrefix.event_le`). -/
theorem env_event_le_Phi {S α : Type}
    (s : MachineState) (driver : Nat → Nat → S → Hash → Decision S) (s0 : S)
    (p : OracleComp HashSpec α) (bad : α → Prop) (eligible : Hash → Prop)
    {Dom : Finset Query} (sub_pool : pool s ⊆ Dom)
    (covers : footprint (liftM p : OracleComp World α) ⊆ Dom)
    (loc : ∀ h, eligible (hide s h) → CapLocalStep s driver h)
    (bridge : ∀ h : Hash, bad (evalWithAnswerFn h p) →
      eligible (hide s h) ∧ stopped driver 0 0 s0 h = 1)
    {a : CapAccess S (Env Dom N)} {u' v' : ℚ}
    (safe : a.Moves (capAttempt driver s Dom))
    (rates : a.Rates (capAttempt driver s Dom) u' v')
    (hu : u' ≤ u) (hv : v' ≤ v)
    (ok : a.Prefix 0 0 s0 (initial s eligible)) :
    Pr[bad | withRandomOracle p] ≤
      ENNReal.ofReal ((𝔼 x : Env Dom N, initial s eligible x) * PhiR 0 0) := by
  have hlen : N ≤ 2 ^ 64 := by unfold N D; decide
  rw [← probEvent_evalSPMF (withRandomOracle p), withRandomOracle_eager p Dom covers,
    probEvent_evalSPMF, probEvent_map, table_probability]
  apply ENNReal.ofReal_le_ofReal
  let score (h : Hash) (tape : Fin N → BitVec 256) : ℝ :=
    (if eligible h then 1 else 0) * stopped driver 0 0 s0 (restore s h tape)
  have htable : (𝔼 g : Dom → BitVec 256,
      if bad (evalWithAnswerFn (extend Dom ∅ g) p) then (1 : ℝ) else 0) ≤
      𝔼 x : Env Dom N, initial s eligible x * stopped (capAttempt driver s Dom) 0 0 s0 x := by
    refine le_trans ?_ ((tape_expect sub_pool hlen score).trans ?_).le
    · refine Finset.expect_le_expect fun g _ => ?_
      let h := extend Dom ∅ g
      change (if bad (evalWithAnswerFn h p) then (1 : ℝ) else 0) ≤
        score (hide s h) (fun i => h (index s h i.val))
      unfold score
      by_cases e : bad (evalWithAnswerFn h p)
      · obtain ⟨hok, hst⟩ := bridge h e
        have hrep := cap_replay s driver (seen hlen s h) (loc h hok) s0
        rw [if_pos e, if_pos hok, hrep, hst, one_mul]
      · rw [if_neg e]
        refine mul_nonneg (by split_ifs <;> norm_num) (stopped_nonneg driver 0 0 s0 _)
    · rw [← Finset.univ_product_univ, Finset.expect_product]
      refine Finset.expect_congr rfl fun g _ => Finset.expect_congr rfl fun tape _ => ?_
      rw [stopped_capAttempt_eq]
      rfl
  exact htable.trans (weighted_stopped_le_PhiR safe rates hu hv 0 0 s0 (initial s eligible) ok)

/-- Moving-limit counterpart of `Uniform2752.RetryPrefix.key_prefix`. -/
theorem cap_key_prefix {S : Type} (s : MachineState) (lost : OracleComp HashSpec Bool)
    {Dom : Finset Query} {a : CapAccess S (Env Dom N)} {s0 : S}
    (sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool), q ∉ Set.range (message s))
    (ready : ∀ x : Env Dom N, evalWithAnswerFn (extend Dom ∅ x.1) lost = false → a.ready 0 0 s0 x)
    (keep : ∀ x : Env Dom N, evalWithAnswerFn (extend Dom ∅ x.1) lost = false →
      ∀ y : Env Dom N, a.free 0 0 s0 x y →
      ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
        extend Dom ∅ x.1 q = extend Dom ∅ y.1 q) :
    a.Prefix 0 0 s0 (initial s (fun h => evalWithAnswerFn h lost = false)) := by
  have value (x : Env Dom N) :
      initial s (fun h => evalWithAnswerFn h lost = false) x =
        if evalWithAnswerFn (extend Dom ∅ x.1) lost = false then (1 : ℝ) else 0 := by
    simp only [initial, Uniform2752.Loop.hide_key s lost sep]
  constructor
  · intro x; rw [value]; split_ifs <;> norm_num
  · intro x nz
    have ok : evalWithAnswerFn (extend Dom ∅ x.1) lost = false := by
      by_contra no
      exact nz ((value x).trans (if_neg no))
    refine ⟨ready x ok, fun y hy => ?_⟩
    rw [value, value, eval_on_footprint lost (keep x ok y hy)]

/-- Moving-limit counterpart of `Uniform2752.RetryPrefix.Signing` for one `(sub, sk, m, lost)`. -/
structure CapSigning {S : Type} (sub : Submission) (sk : SecretKey) (m : Message)
    (lost : OracleComp HashSpec Bool)
    (driver : Nat → Nat → S → Hash → Decision S) (s0 : S) (u' v' : ℚ) where
  domain : Finset Query
  pool_in : pool (initialState sub .sign (sk, m)) ⊆ domain
  covers : footprint (liftM (withKeyEvent lost (sub.run .sign (sk, m))) :
    OracleComp World _) ⊆ domain
  sep : ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
    q ∉ Set.range (message (initialState sub .sign (sk, m)))
  local_step : ∀ h, evalWithAnswerFn h lost = false → CapLocalStep (initialState sub .sign (sk, m)) driver h
  access : CapAccess S (Env domain N)
  ready : ∀ x, evalWithAnswerFn (extend domain ∅ x.1) lost = false → access.ready 0 0 s0 x
  keep : ∀ x, evalWithAnswerFn (extend domain ∅ x.1) lost = false →
    ∀ y, access.free 0 0 s0 x y →
    ∀ q ∈ footprint (liftM lost : OracleComp World Bool),
      extend domain ∅ x.1 q = extend domain ∅ y.1 q
  moves : access.Moves (capAttempt driver (initialState sub .sign (sk, m)) domain)
  rates : access.Rates (capAttempt driver (initialState sub .sign (sk, m)) domain) u' v'

/-- Good-key probability identity on `Env frame.domain N`. -/
theorem CapSigning.key_mass {S : Type} {sub : Submission} {sk : SecretKey} {m : Message}
    {lost : OracleComp HashSpec Bool}
    {driver : Nat → Nat → S → Hash → Decision S} {s0 : S} {u' v' : ℚ}
    (frame : CapSigning sub sk m lost driver s0 u' v') :
    ENNReal.ofReal (𝔼 x : Env frame.domain N,
      initial (initialState sub .sign (sk, m)) (fun h => evalWithAnswerFn h lost = false) x) =
      Pr[fun b => b = false | withRandomOracle lost] := by
  rw [← key_projection_local lost (sub.run .sign (sk, m)),
    ← probEvent_evalSPMF (withRandomOracle (withKeyEvent lost (sub.run .sign (sk, m)))),
    withRandomOracle_eager _ frame.domain frame.covers,
    probEvent_evalSPMF, probEvent_map, table_probability]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [initial, Uniform2752.Loop.hide_key (initialState sub .sign (sk, m)) lost frame.sep,
    Fintype.expect_const, Function.comp_apply, withKeyEvent, evalWithAnswerFn_bind,
    evalWithAnswerFn_pure]

/-- Joint sign-failure bound on `Env frame.domain N`:
`Pr[good key ∧ output = none] ≤ Pr[good key] * Phi(0, 0)`. -/
theorem CapSigning.joint {S : Type} {sub : Submission} {sk : SecretKey} {m : Message}
    {lost : OracleComp HashSpec Bool}
    {driver : Nat → Nat → S → Hash → Decision S} {s0 : S} {u' v' : ℚ}
    (frame : CapSigning sub sk m lost driver s0 u' v')
    (hu : u' ≤ u) (hv : v' ≤ v)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
      stopped driver 0 0 s0 h = 1) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] ≤
      Pr[fun b => b = false | withRandomOracle lost] * ENNReal.ofReal (PhiR 0 0) := by
  let entry := initialState sub .sign (sk, m)
  have hjoint : CostBound.joint lost (sub.run .sign (sk, m)) =
      withKeyEvent lost (sub.run .sign (sk, m)) := rfl
  rw [hjoint]
  refine (env_event_le_Phi entry driver s0 (withKeyEvent lost (sub.run .sign (sk, m)))
    (fun r => r.1 = false ∧ r.2.output = none)
    (fun h => evalWithAnswerFn h lost = false)
    frame.pool_in frame.covers ?_ ?_ frame.moves frame.rates hu hv
    (cap_key_prefix entry lost frame.sep frame.ready frame.keep)).trans_eq ?_
  · intro h hok
    rw [Uniform2752.Loop.hide_key entry lost frame.sep] at hok
    exact frame.local_step h hok
  · intro h hev
    simp only [withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hev
    exact ⟨(Uniform2752.Loop.hide_key entry lost frame.sep h).trans hev.1,
      cover h hev.1 hev.2⟩
  · rw [ENNReal.ofReal_mul' (PhiR_nonneg 0 0), frame.key_mass]

/-- Strict `< (58 / 10000) / 2 ^ 395` corollary of `CapSigning.joint`. -/
theorem CapSigning.joint_lt {S : Type} {sub : Submission} {sk : SecretKey} {m : Message}
    {lost : OracleComp HashSpec Bool}
    {driver : Nat → Nat → S → Hash → Decision S} {s0 : S} {u' v' : ℚ}
    (frame : CapSigning sub sk m lost driver s0 u' v')
    (hu : u' ≤ u) (hv : v' ≤ v)
    (cover : ∀ h, evalWithAnswerFn h lost = false →
      (evalWithAnswerFn h (sub.run .sign (sk, m))).output = none →
      stopped driver 0 0 s0 h = 1) :
    Pr[fun r => r.1 = false ∧ r.2.output = none |
      withRandomOracle (CostBound.joint lost (sub.run .sign (sk, m)))] <
      (58 / 10000 : ENNReal) / 2 ^ 395 := by
  refine (frame.joint hu hv cover).trans_lt ?_
  exact (mul_le_of_le_one_left' probEvent_le_one).trans_lt PhiR_zero_lt_ennreal

/-- Assemble `FailureEvidence` (`Assembly2752.FailureEvidence.direct`) directly from a per-message
cap stop bound `≤ (58 / 10000) / 2 ^ 395` and `eK ≤ 2047 / 2 ^ 139`. -/
theorem failures_of_cap_tail {sub : Submission}
    {model : ∀ sk : SecretKey, AverageSign (fun m => sub.run .sign (sk, m))}
    {lost : SecretKey → OracleComp HashSpec Bool} {eK : ENNReal}
    (tail : ∀ sk m,
      Pr[fun r => r.1 = false ∧ r.2.output = none |
        withRandomOracle (CostBound.joint (lost sk) (sub.run .sign (sk, m)))] ≤
        (58 / 10000 : ENNReal) / 2 ^ 395)
    (hK : eK ≤ (2047 : ENNReal) / 2 ^ 139) :
    FailureEvidence sub model lost eK := by
  refine FailureEvidence.direct ((1 : ENNReal) / 2 ^ 395)
    (fun sk m => (tail sk m).trans cap_ennreal_lt_one_div_395.le) ?_
  exact (add_le_add hK le_rfl).trans_eq ShrincsGolf.Submission.frames_only_budget

end PrefixRandomOracle

#print axioms PhiR_zero_lt_ennreal
#print axioms cap_ennreal_lt_one_div_395
#print axioms PhiR_zero_lt_one_div_395
#print axioms StepRates.of_real_ind
#print axioms prob_stop_le_Phi
#print axioms probOutput_stop_le_Phi
#print axioms prob_stop_zero_lt
#print axioms simulateQ_runAux_eq
#print axioms withRandomOracle_run_eq
#print axioms runHash_stop_zero_lt
#print axioms table_event_le_Phi
#print axioms goodKeyWeight_mass
#print axioms table_joint_sign_le_Phi
#print axioms table_joint_sign_lt
#print axioms joint_sign_stop_le_Phi
#print axioms joint_sign_stop_lt
#print axioms cap_replay
#print axioms stopped_capAttempt_eq
#print axioms env_event_le_Phi
#print axioms cap_key_prefix
#print axioms CapSigning.key_mass
#print axioms CapSigning.joint
#print axioms CapSigning.joint_lt
#print axioms failures_of_cap_tail

end Alias29.U2752.SignLogCapStop
