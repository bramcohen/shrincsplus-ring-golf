import Alias29ColumnContest
import Keygen2752
import Assembly2752

/-! Statement and proofs; built by the lead before landing.

The `floor` input of `Uniform2752.Leaf221Glue.security_of_leaf` (`Uniform2752Leaf221Glue.lean:47`) from the key evidence.

The bridge between the two call counts is DEFINITIONAL, so it is proved and no hypothesis remains:
* `Alias29.Contest.calls h p` (`Alias29ColumnContest.lean:404`) and
  `ShrincsGolfCandidate.S2795.Machine.Base.hashCalls h p` (`Alias29Sim.lean:56`) are the same `OracleComp.construct`
  fold (`1 + next (h q)` per query): `calls_eq_hashCalls` is `rfl`.
* `run_calls`: `calls h (sub.run p input)` is the calls of `Riscv.execute ..`, because `Submission.run`
  (`ShrincsGolf/Programs.lean:70`) binds the execution to a `pure`.
* `three_le_calls`: `Keygen.Local` (`Keygen2752.lean:101`) gives `ExecSim (Result ..) (execute ..) (pkey.tagged sk)`
  (`Local.sim`); `ExecSim.eval` puts `3 ≤ hashCalls h (pkey.tagged sk)` in the fifth field of `Result`, and
  `ExecSim.hashCalls_eq` (`Alias29Sim.lean:176`) equates the calls of the execution and of the model.
* `machine_calls`: `machinePrograms sub p input = (·.output) <$> sub.run p input`, and `calls_map`.
* `mfloor_of_key`: from `KeyEvidence` (`Assembly2752.lean:21`), `3 ≤ calls h (machinePrograms s .keygen sk)` for every
  `h sk`.
* `floor_of_calls`: the `floor` hypothesis of `security_of_leaf`, from `security_below_keygen_of`
  (`Alias29ColumnContest.lean:584`) and `machine_game`.
* `floor_of_key`: the two together.

Hypotheses: none beyond the key evidence `k : KeyEvidence s A` (whose `path` is `Keygen.Local` for every `sk`, and
`fits`). Joint satisfiability: the statements are theorems about definitions of main, with the evidence a hypothesis. -/

set_option autoImplicit false

namespace Uniform2752.FloorBridge
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist
open Alias29.Contest
open ShrincsGolfCandidate.S2795.Machine.Base (hashCalls ExecSim)

theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    Alias29.Contest.calls h p = hashCalls h p := rfl

/-- The calls of a run are the calls of its execution. -/
theorem run_calls (sub : Submission) (program : Program) (input : Input sub.sizes program) (h : Hash) :
    Alias29.Contest.calls h (sub.run program input) =
      Alias29.Contest.calls h
        (Riscv.execute (sub.image program) CYCLE_LIMIT (initialState sub program input)) := by
  unfold ShrincsGolf.Submission.run
  rw [calls_bind]
  simp [calls_pure]

/-- At least three calls in the model of key generation, hence in the run. -/
theorem three_le_calls {s : Submission} {A : Type} {b : Alias29.U2752.Keygen.Budget}
    {pkey : Alias29.U2752.Keygen.Plan A} {sk : SecretKey}
    (lc : Alias29.U2752.Keygen.Local s b pkey sk) (fits : b.bound < CYCLE_LIMIT) (h : Hash) :
    3 ≤ Alias29.Contest.calls h (s.run .keygen sk) := by
  have sim := lc.sim fits
  have e := sim.eval h
  have c := sim.hashCalls_eq h
  unfold Alias29.U2752.Keygen.Result at e
  have e3 := e.2.2.2.2.1
  exact e3.trans (c.symm.le.trans
    ((calls_eq_hashCalls h _).symm.le.trans (run_calls s .keygen sk h).symm.le))

theorem machine_calls (sub : Submission) (h : Hash) (sk : SecretKey) :
    Alias29.Contest.calls h (machinePrograms sub .keygen sk) =
      Alias29.Contest.calls h (sub.run .keygen sk) := by
  show Alias29.Contest.calls h ((·.output) <$> sub.run .keygen sk) = _
  exact calls_map h _ _

/-- The call floor of the machine key generation, from the key evidence. -/
theorem mfloor_of_key {s : Submission} {A : Type} (k : Alias29.U2752.KeyEvidence s A) :
    ∀ (h : Hash) (sk : SecretKey), 3 ≤ Alias29.Contest.calls h (machinePrograms s .keygen sk) := by
  intro h sk
  rw [machine_calls]
  exact three_le_calls (k.path sk) k.fits h

/-- The `floor` hypothesis of `security_of_leaf`, from the call floor. -/
theorem floor_of_calls {sub : Submission}
    (mfloor : ∀ (h : Hash) (sk : SecretKey), 3 ≤ Alias29.Contest.calls h (machinePrograms sub .keygen sk)) :
    ∀ (adversary : Adversary sub.sizes) (Q : Nat), 1 ≤ Q → Q < 3 →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | sub.securityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS := by
  intro adv Q _ hlt
  have z := security_below_keygen_of (machinePrograms sub) 3 mfloor adv Q hlt
  have e : sub.securityExperiment adv = experiment (machinePrograms sub) adv := by
    unfold ShrincsGolf.Submission.securityExperiment Alias29.Contest.experiment
    rw [machine_game]
  have hz : Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q | sub.securityExperiment adv] = 0 := by
    rw [e]
    exact z
  exact (le_of_eq hz).trans zero_le

/-- The `floor` input of `security_of_leaf`, from the key evidence. -/
theorem floor_of_key {s : Submission} {A : Type} (k : Alias29.U2752.KeyEvidence s A) :
    ∀ (adversary : Adversary s.sizes) (Q : Nat), 1 ≤ Q → Q < 3 →
      Pr[fun (won, calls) => won = true ∧ calls ≤ Q | s.securityExperiment adversary]
        ≤ (Q : ENNReal) / 2 ^ SECURITY_BITS :=
  floor_of_calls (mfloor_of_key k)

#print axioms calls_eq_hashCalls
#print axioms run_calls
#print axioms three_le_calls
#print axioms machine_calls
#print axioms mfloor_of_key
#print axioms floor_of_calls
#print axioms floor_of_key
end Uniform2752.FloorBridge
