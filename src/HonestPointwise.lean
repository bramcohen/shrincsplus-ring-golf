import Alias29Sim
import RunOutputExact
import Uniform2754CompletenessLostKeyRun

/-! Transport a joint ideal failure bound to the machine for section 3.2.
Only failed sign runs outside the shared key event need to correspond.
The proof uses the output-level keygen and verification premises of
`completeness_of_lost_key_run` directly. -/

open Alias29.Contest OracleComp OracleComp.EvalDist ShrincsGolf
set_option autoImplicit false

namespace Alias29.Contest

/-- The key event and the sign computation use the same oracle. -/
def withKeyEvent {α : Type} (lost : OracleComp HashSpec Bool) (sign : OracleComp HashSpec α) :
    OracleComp HashSpec (Bool × α) := do
  let l ← lost
  let r ← sign
  pure (l, r)

/-- Transport a joint event by a pointwise implication on every fixed hash.
A single finite table covers both programs, including the key event. -/
theorem withKeyEvent_le {α β : Type} (lost : OracleComp HashSpec Bool)
    (p : OracleComp HashSpec α) (q : OracleComp HashSpec β)
    (e : Bool × α → Prop) (f : Bool × β → Prop)
    (step : ∀ h : Hash, e (evalWithAnswerFn h lost, evalWithAnswerFn h p) →
      f (evalWithAnswerFn h lost, evalWithAnswerFn h q)) :
    Pr[e | withRandomOracle (withKeyEvent lost p)] ≤
      Pr[f | withRandomOracle (withKeyEvent lost q)] := by
  classical
  let D := footprint (liftM (withKeyEvent lost p) : OracleComp World (Bool × α)) ∪
    footprint (liftM (withKeyEvent lost q) : OracleComp World (Bool × β))
  rw [← probEvent_evalSPMF (withRandomOracle (withKeyEvent lost p)),
    ← probEvent_evalSPMF (withRandomOracle (withKeyEvent lost q)),
    withRandomOracle_eager _ D Finset.subset_union_left,
    withRandomOracle_eager _ D Finset.subset_union_right,
    probEvent_evalSPMF, probEvent_evalSPMF, probEvent_map, probEvent_map]
  apply probEvent_mono
  intro g _
  simpa only [Function.comp_apply, withKeyEvent, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    using step (extend D ∅ g)

end Alias29.Contest

namespace ShrincsGolf.Submission

variable {s : Submission}

open ShrincsGolfCandidate.S2795.Machine.Base (ExecSim)

/-- One program at a time, a simulation postcondition suffices if it gives
the output, including the unsuccessful case. Other programs may use
different simulations or direct proofs. -/
theorem run_output_of_sim (p : Program) (i : Input s.sizes p)
    {ideal : OracleComp HashSpec (Option (Output s.sizes p))}
    {R : Riscv.Execution → Option (Output s.sizes p) → Nat → Nat → Prop}
    (sim : ExecSim R (Riscv.execute (s.image p) CYCLE_LIMIT (initialState s p i)) ideal)
    (read : ∀ e v blocks calls, R e v blocks calls →
      (if e.exit = .success then some (readOutput s.sizes s.layout p e.state) else none) = v)
    (h : Hash) :
    (evalWithAnswerFn h (s.run p i)).output = evalWithAnswerFn h ideal := by
  rw [s.run_output_eq]
  exact read _ _ _ _ (sim.eval h)

/-- A one-way implication on failed sign runs suffices. The sign programs
can differ on lost keys and can make different queries. In particular, the
sign component of `Images.Agrees` supplies this implication by rewriting. -/
theorem completeness_of_joint_ideal_tail
    (lost : SecretKey → OracleComp HashSpec Bool) {eK eT : ENNReal}
    (keygen : ∀ (h : Hash) (sk : SecretKey), ∃ pk,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (verify_sign : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig →
      (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true)
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)
    (ideal : SecretKey → Message → OracleComp HashSpec (Option (Output s.sizes .sign)))
    (fail : ∀ h : Hash, ∀ sk m, evalWithAnswerFn h (lost sk) = false →
      (evalWithAnswerFn h (s.run .sign (sk, m))).output = none →
      evalWithAnswerFn h (ideal sk m) = none)
    (tail : ∀ sk m, Pr[fun p => p.1 = false ∧ p.2 = none |
      withRandomOracle (withKeyEvent (lost sk) (ideal sk m))] ≤ eT)
    (budget : eK + (2 : ENNReal) ^ 256 * eT ≤ FAILURE) : s.Completeness := by
  refine s.completeness_of_lost_key_run lost eK eT keygen verify_sign key ?_ budget
  intro sk m
  refine le_trans ?_ (tail sk m)
  change Pr[fun p => p.1 = false ∧ p.2.output = none |
    withRandomOracle (withKeyEvent (lost sk) (s.run .sign (sk, m)))] ≤ _
  apply withKeyEvent_le
  intro h hp
  exact ⟨hp.1, fail h sk m hp.1 hp.2⟩

set_option exponentiation.threshold 512

/-- When 2^-389 covers the entire per-message tail, count the key event once. -/
theorem retry_only_budget :
    (31 : ENNReal) / 2^133 + 2^256 * (1 / 2^389) = FAILURE := by
  have real : (31 : ℝ) / 2^133 + 2^256 * (1 / 2^389) = 1 / 2^128 := by norm_num
  have h := congrArg ENNReal.ofReal real
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa [FAILURE, ENNReal.ofReal_pow] using h

/-- The corresponding allowance if the stronger 2^-395 bound is kept. -/
theorem frames_only_budget :
    (2047 : ENNReal) / 2^139 + 2^256 * (1 / 2^395) = FAILURE := by
  have real : (2047 : ℝ) / 2^139 + 2^256 * (1 / 2^395) = 1 / 2^128 := by norm_num
  have h := congrArg ENNReal.ofReal real
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa [FAILURE, ENNReal.ofReal_pow] using h

#print axioms Alias29.Contest.withKeyEvent_le
#print axioms run_output_of_sim
#print axioms completeness_of_joint_ideal_tail
#print axioms retry_only_budget
#print axioms frames_only_budget
end ShrincsGolf.Submission
