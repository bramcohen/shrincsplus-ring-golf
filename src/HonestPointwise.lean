import Alias29Sim
import RunOutputExact
import Uniform2754CompletenessLostKeyRun
import Uniform2754RetryBridge

/-! Completeness from fixed-hash outputs, with one shared key event.
The two programs may query different addresses or use different orderings.
Termination lets us take the cycle cap at CYCLE_LIMIT without a moment bound.
The statements apply at any signature size, including 2,752 bytes. -/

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

/-- Only the optional outputs must agree for each hash, program and input.
This leaves traces, compression counts and cycle counts unconstrained. -/
def SameOutputs (s : Submission) (P : Programs s.sizes) : Prop :=
  ∀ (h : Hash) (p : Program) (i : Input s.sizes p),
    (evalWithAnswerFn h (s.run p i)).output = evalWithAnswerFn h (P p i)

variable {s : Submission} {P : Programs s.sizes}

theorem SameOutputs.of_image (image : machinePrograms s = P) : s.SameOutputs P := by
  subst P
  intro h p i
  simp only [machinePrograms, evalWithAnswerFn_map]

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

theorem SameOutputs.keygen (image : s.SameOutputs P)
    (total : ∀ (h : Hash) (sk : SecretKey), ∃ pk, evalWithAnswerFn h (P .keygen sk) = some pk)
    (h : Hash) (sk : SecretKey) :
    ∃ pk, (evalWithAnswerFn h (s.run .keygen sk)).output = some pk := by
  rw [image h .keygen sk]
  exact total h sk

theorem SameOutputs.verify_sign (image : s.SameOutputs P)
    (issued : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (h : Hash) (sk : SecretKey) (m : Message) (pk : PublicKey) (sig : Bytes s.sizes.signature)
    (hk : (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (hs : (evalWithAnswerFn h (s.run .sign (sk, m))).output = some sig) :
    (evalWithAnswerFn h (s.run .verify (m, pk, sig))).output.isSome = true := by
  rw [image h .keygen sk] at hk
  rw [image h .sign (sk, m)] at hs
  rw [image h .verify (m, pk, sig), issued h sk m pk sig hk hs]
  rfl

/-- Transfer a joint failure bound from the ideal signer without any
comparison of instruction counts. The key event remains inside the draw. -/
theorem SameOutputs.sign_tail (image : s.SameOutputs P)
    (lost : OracleComp HashSpec Bool) (sk : SecretKey) (m : Message) :
    Pr[fun p => p.1 = false ∧ p.2.output = none |
        withRandomOracle (withKeyEvent lost (s.run .sign (sk, m)))] ≤
      Pr[fun p => p.1 = false ∧ p.2 = none |
        withRandomOracle (withKeyEvent lost (P .sign (sk, m)))] := by
  apply withKeyEvent_le
  intro h hp
  exact ⟨hp.1, (image h .sign (sk, m)).symm.trans hp.2⟩

/-- At the cycle limit every terminating run is already within the cap.
This removes the separate cycle-cap tail from the completeness budget. -/
theorem sign_tail_of_termination (term : s.Termination)
    (lost : OracleComp HashSpec Bool) (sk : SecretKey) (m : Message) :
    Pr[fun p => p.1 = false ∧ p.2.output = none |
        withRandomOracle (withKeyEvent lost (s.run .sign (sk, m)))] ≤
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ CYCLE_LIMIT |
        withRandomOracle (withKeyEvent lost (s.run .sign (sk, m)))] := by
  apply withKeyEvent_le
  intro h hp
  exact ⟨hp.1, hp.2, (term h .sign (sk, m)).le⟩

set_option exponentiation.threshold 512 in
/-- With one per-message term of 2^-389 the remaining key allowance is exact. -/
theorem retry_only_budget :
    (31 : ENNReal) / 2^133 + 2^256 * (1 / 2^389) = FAILURE := by
  have real : (31 : ℝ) / 2^133 + 2^256 * (1 / 2^389) = 1 / 2^128 := by norm_num
  have h := congrArg ENNReal.ofReal real
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa [FAILURE, ENNReal.ofReal_pow] using h

open Short2755.Primary.RootGame.RetryBudget

variable (image : s.SameOutputs P)
    (total : ∀ (h : Hash) (sk : SecretKey), ∃ pk, evalWithAnswerFn h (P .keygen sk) = some pk)
    (issued : ∀ (h : Hash) (sk : SecretKey) (m : Message) pk sig,
      evalWithAnswerFn h (P .keygen sk) = some pk →
      evalWithAnswerFn h (P .sign (sk, m)) = some sig →
      evalWithAnswerFn h (P .verify (m, pk, sig)) = some ())
    (lost : SecretKey → OracleComp HashSpec Bool) {eK : ENNReal}
    (key : ∀ sk, Pr[fun b => b = true | withRandomOracle (lost sk)] ≤ eK)

include image total issued key

/-- An ideal sign failure bound outside the shared key event transfers
to the machine under output agreement, without any cycle hypothesis. -/
theorem SameOutputs.completeness_of_ideal_tail {eT : ENNReal}
    (tail : ∀ sk m, Pr[fun p => p.1 = false ∧ p.2 = none |
        withRandomOracle (withKeyEvent (lost sk) (P .sign (sk, m)))] ≤ eT)
    (budget : eK + (2 : ENNReal) ^ 256 * eT ≤ FAILURE) :
    s.Completeness :=
  s.completeness_of_lost_key_run lost eK eT (image.keygen total) (image.verify_sign issued)
    key (fun sk m => (image.sign_tail (lost sk) sk m).trans (tail sk m)) budget

/-- The tail may come from any analysis of the terminating sign run. -/
theorem SameOutputs.completeness_of_terminated_tail
    (hK : eK ≤ 31 / 2^133) (term : s.Termination)
    (tail : ∀ sk m,
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ CYCLE_LIMIT |
        withRandomOracle (withKeyEvent (lost sk) (s.run .sign (sk, m)))] ≤ 1 / 2^389) :
    s.Completeness :=
  s.completeness_of_lost_key_run lost eK (1 / 2^389) (image.keygen total)
    (image.verify_sign issued) key
    (fun sk m => (sign_tail_of_termination term (lost sk) sk m).trans (tail sk m))
    ((add_le_add hK le_rfl).trans_eq retry_only_budget)

/-- A variant of `completeness_2752` for any signature size.
Use the same loop comparison at the cycle limit. Termination supplies
the missing side of that event, with no separate cycle moment. -/
theorem SameOutputs.completeness_of_terminated_loop
    (hK : eK ≤ 31 / 2^133) (term : s.Termination)
    (f : SecretKey → Message → ℕ → ℕ → ℚ) (a b : ℚ)
    (ha : 1/120000 ≤ a) (hb : b - a ≤ b * D) (le : a ≤ b) (unit : b ≤ 1)
    (start : ∀ sk m k, f sk m 0 k ≤ 1) (stop : ∀ sk m n, f sk m n 0 ≤ 1)
    (recurrence : ∀ sk m n k,
      f sk m (n+1) (k+1) ≤ (1-b) * f sk m n (k+1) + (b-a) * f sk m n k)
    (loop : ∀ sk m,
      Pr[fun p => p.1 = false ∧ p.2.output = none ∧ p.2.cycles ≤ CYCLE_LIMIT |
        withRandomOracle (withKeyEvent (lost sk) (s.run .sign (sk, m)))] ≤
          ENNReal.ofReal ((f sk m (2^25) 26 : ℚ) : ℝ)) :
    s.Completeness := by
  refine image.completeness_of_terminated_tail total issued lost key hK term ?_
  intro sk m
  refine (loop sk m).trans ?_
  exact ofReal_f_le389 (f sk m)
    (envelope25 (f sk m) a b ha hb le unit (start sk m) (stop sk m) (recurrence sk m))

#print axioms Alias29.Contest.withKeyEvent_le
#print axioms SameOutputs.of_image
#print axioms run_output_of_sim
#print axioms SameOutputs.keygen
#print axioms SameOutputs.verify_sign
#print axioms SameOutputs.sign_tail
#print axioms sign_tail_of_termination
#print axioms retry_only_budget
#print axioms SameOutputs.completeness_of_ideal_tail
#print axioms SameOutputs.completeness_of_terminated_tail
#print axioms SameOutputs.completeness_of_terminated_loop
end ShrincsGolf.Submission
