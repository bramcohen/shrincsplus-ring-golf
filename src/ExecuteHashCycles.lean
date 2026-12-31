import ShrincsGolf.Riscv
namespace ShrincsGolf.Riscv
open OracleComp OracleSpec RiscvZkvm.Rv64
def HashCharged (r : Execution) : Prop :=
 ORACLE_QUERY_RISCV_CYCLES * r.compressions ≤ r.cycles
theorem HashCharged.charge {r : Execution} (h : HashCharged r) {cycles blocks : Nat}
  (hb : ORACLE_QUERY_RISCV_CYCLES * blocks ≤ cycles) :
  HashCharged (r.charge cycles blocks) := by
 unfold HashCharged Execution.charge at *
 simp only [Nat.mul_add]
 omega
theorem execute_hashCharged (image : Image) (hash : Hash) :
  ∀ (steps : Nat) (state : MachineState),
    HashCharged (evalWithAnswerFn hash (execute image steps state)) := by
 intro steps
 induction steps with
 | zero =>
   intro state
   simp [execute, HashCharged]
 | succ n ih =>
   intro state
   simp only [execute]
   repeat' split
   all_goals first
    | (simp [HashCharged]; done)
    | (simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
       exact (ih _).charge (by simp))
#print axioms execute_hashCharged
end ShrincsGolf.Riscv
