import Alias29Sim

/-! UNTESTED. Universal ceilings transfer from the terminal relation of `ExecSim` to the evaluated
run. Any plan return value and any rejection is allowed: the premise only constrains the execution
fields, for every return value and tallies the relation can produce. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec

theorem ExecSim.cycles_le {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β} {C : Nat}
    (hsim : ExecSim R exec ideal) (hR : ∀ e b blks calls, R e b blks calls → e.cycles ≤ C)
    (h : Hash) : (evalWithAnswerFn h exec).cycles ≤ C :=
  hR _ _ _ _ (hsim.eval h)

theorem ExecSim.compressions_le {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β} {K : Nat}
    (hsim : ExecSim R exec ideal) (hR : ∀ e b blks calls, R e b blks calls → e.compressions ≤ K)
    (h : Hash) : (evalWithAnswerFn h exec).compressions ≤ K :=
  hR _ _ _ _ (hsim.eval h)

theorem ExecSim.cycles_lt {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (hR : ∀ e b blks calls, R e b blks calls → e.cycles < CYCLE_LIMIT)
    (h : Hash) : (evalWithAnswerFn h exec).cycles < CYCLE_LIMIT :=
  hR _ _ _ _ (hsim.eval h)

#print axioms ExecSim.cycles_le
end ShrincsGolfCandidate.S2795.Machine.Base
