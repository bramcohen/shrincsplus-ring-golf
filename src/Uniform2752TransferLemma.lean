import Alias29ColumnContest

/-! Statement and proofs; built by the lead before landing.

The transfer step on its own: the machine's winning-within-budget probability is at most the ideal program's, under
`hout` (outputs agree on every fixed hash) and `hcalls` (the ideal makes at most as many hash calls as the machine).
It is the body of `Alias29.Contest.security_of_ideal` (`Alias29ColumnContest.lean:563`) and of
`security_of_ideal_ge` (`Uniform2754FinalCandidateSecureMachine.lean:87`) with the conclusion `Q / 2 ^ 127` (the
`hsec` application) removed, restated and reproved by the same steps: `counted_event_le`, `machine_game`,
`budget_dom`, `game_dom`, `raw_dom`. Generic in `Sizes` (any `sub : Submission`, `ideal : Programs sub.sizes`) and in
`Q` (no `1 <= Q`, no `3 <= Q`). Neither source file is edited.

* `machine_le_ideal`: `Pr[won ∧ calls ≤ Q | sub.securityExperiment adv] ≤ Pr[won ∧ calls ≤ Q | experiment ideal adv]`.
* `security_of_ideal_ge'`: the `Q ≥ 3` consequence, with the ideal bound `hsec` as a hypothesis, as in
  `security_of_ideal_ge`.

Hypotheses: `hout`, `hcalls` (the machine against the ideal program; facts about a 2,752 image and ideal program, neither
of which exists on main yet: this lemma is generic and needs none). Joint satisfiability: `ideal := machinePrograms sub`
satisfies `hout` and `hcalls` (outputs equal, call counts equal), so they are jointly satisfiable. -/

namespace Alias29.Contest
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 1200000

theorem machine_le_ideal {sub : Submission} {ideal : Programs sub.sizes}
    (hout : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input))
    (adv : Adversary sub.sizes) (Q : Nat) :
    Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q | sub.securityExperiment adv] ≤
      Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q | experiment ideal adv] := by
  refine counted_event_le (sub.game adv) (game ideal adv)
    (fun r => r.1 = true ∧ r.2 ≤ Q) (fun r => r.1 = true ∧ r.2 ≤ Q) ?_
  intro h
  rw [← machine_game sub adv]
  apply budget_dom h (game (machinePrograms sub) adv) (game ideal adv) _ (fun r => r = true) Q
  apply game_dom h (machinePrograms sub) ideal
  intro p input
  apply raw_dom h (machinePrograms sub p input) (ideal p input)
  · rw [machinePrograms, evalWithAnswerFn_map]; exact hout h p input
  · rw [machinePrograms, calls_map]; exact hcalls h p input

/-- The `Q ≥ 3` consequence, as in `security_of_ideal_ge`. -/
theorem security_of_ideal_ge' {sub : Submission} {ideal : Programs sub.sizes}
    (hsec : ∀ (adv : Adversary sub.sizes) (Q : Nat), 3 ≤ Q →
      Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q | experiment ideal adv] ≤
        (Q : ENNReal) / 2 ^ SECURITY_BITS)
    (hout : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (hcalls : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input))
    (adv : Adversary sub.sizes) (Q : Nat) (hQ : 3 ≤ Q) :
    Pr[fun r : Bool × ℕ => r.1 = true ∧ r.2 ≤ Q | sub.securityExperiment adv] ≤
      (Q : ENNReal) / 2 ^ SECURITY_BITS :=
  (machine_le_ideal hout hcalls adv Q).trans (hsec adv Q hQ)

#print axioms machine_le_ideal
#print axioms security_of_ideal_ge'
end Alias29.Contest
