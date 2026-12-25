import Alias29ColumnContest
import Alias29Sim
import HonestSignCharge
import RunPreservesCost

/-! A call with query index n consumes n+1 blocks. Track the extra n along the
actual answer path, including repeated calls. This separates the outstanding
multi-block charge from the existing call count of an ideal signing program. -/

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure)
open ShrincsGolfCandidate.S2795.Machine.Base (ExecSim)

namespace Alias29.Contest

/-- The number of blocks after the first one of each query. -/
def extraBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => q.1 + next (h q)) p

theorem compBlocks_eq_calls_add {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    compBlocks h p = calls h p + extraBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k ih =>
    change q.1 + 1 + compBlocks h (k (h q)) =
      (1 + calls h (k (h q))) + (q.1 + extraBlocks h (k (h q)))
    rw [ih]
    omega

#print axioms compBlocks_eq_calls_add
end Alias29.Contest

namespace ShrincsGolf
open Alias29.Contest

/-- The machine charges precisely the sum of query lengths, for all exit modes. -/
theorem Riscv.execute_compressions (image : Riscv.Image) (h : Hash) (steps : Nat)
    (state : RiscvZkvm.Rv64.MachineState) :
    (evalWithAnswerFn h (Riscv.execute image steps state)).compressions =
      compBlocks h (Riscv.execute image steps state) := by
  have query (q : Query) :
      compBlocks h (liftM (HashSpec.query q) : OracleComp HashSpec _) = q.blocks :=
    ShrincsGolfCandidate.S2795.Scheme.compBlocks_hQuery h q
  induction steps generalizing state with
  | zero => rfl
  | succ n ih =>
    simp only [Riscv.execute]
    repeat' split
    all_goals first
      | rfl
      | simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Riscv.Execution.charge,
          compBlocks_bind, compBlocks_pure, query, ih, Nat.add_zero, Nat.zero_add]

theorem Submission.run_compressions_eq_calls_add (s : Submission) (h : Hash) (p : Program)
    (input : Input s.sizes p) :
    (evalWithAnswerFn h (s.run p input)).compressions =
      calls h (s.run p input) + extraBlocks h (s.run p input) := by
  rw [← compBlocks_eq_calls_add, s.run_compressions, Riscv.execute_compressions]
  simp only [Submission.run, compBlocks_bind, compBlocks_pure, Nat.add_zero]

/-- Transfer the ideal signer's cost to the honest experiment. If keygen failed
the sign charge is zero. The simulation preserves the sequence of queries. -/
theorem Submission.honest_sign_le_calls_add (s : Submission) (h : Hash)
    (sk : SecretKey) (m : Message) {β : Type} {ideal : OracleComp HashSpec β}
    {R : Riscv.Execution → β → Nat → Nat → Prop}
    (sim : ExecSim R (Riscv.execute (s.image .sign) CYCLE_LIMIT
      (initialState s .sign (sk, m))) ideal) :
    (evalWithAnswerFn h (s.honest sk m)).compressions .sign ≤
      calls h ideal + extraBlocks h ideal := by
  cases hk : (evalWithAnswerFn h (s.run .keygen sk)).output with
  | none =>
    rw [s.honest_sign_charge_of_keygen_failed h sk m hk]
    exact Nat.zero_le _
  | some pk =>
    rw [s.honest_sign_charge_of_reached h sk m pk hk, s.run_compressions h .sign (sk, m),
      Riscv.execute_compressions, sim.compBlocks_eq h, compBlocks_eq_calls_add]

#print axioms Riscv.execute_compressions
#print axioms Submission.run_compressions_eq_calls_add
#print axioms Submission.honest_sign_le_calls_add
end ShrincsGolf
