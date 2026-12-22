import Uniform2754LightWitnessIdeal

namespace Short2755.Primary.RootGame.Alias29.External.Final2754
open _root_.Alias29.Contest ShrincsGolf
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
open Reentry.Ledger2754
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

/-- All comparisons and events refer to this submission's sizes. -/
theorem security_of_witnesses (sub : Submission) (ideal : Programs sub.sizes)
    (budget : ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain)
    (out : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      (evalWithAnswerFn h (sub.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input sub.sizes p),
      calls h (ideal p input) ≤ calls h (sub.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (events : ∀ (player : Adversary sub.sizes) (Q : ℕ), 3 ≤ Q → Q ≤ 2^127 →
      Nonempty (EventWitness Q
        (Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment ideal player]))) :
    sub.Security :=
  security_of_ideal (sub := sub) (ideal := ideal)
    (ideal_of_witnesses ideal budget kg events) out fund

#print axioms security_of_witnesses
end Short2755.Primary.RootGame.Alias29.External.Final2754
