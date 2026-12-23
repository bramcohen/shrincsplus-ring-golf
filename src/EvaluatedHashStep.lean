import Alias29Rv

/-! UNTESTED. One evaluated hash step: a valid hash ECALL makes the evaluated result at fuel `+1`
the evaluated result at the state with the oracle answer written, charged
`ORACLE_QUERY_RISCV_CYCLES` per block and the query's blocks. From `execute_hash`. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_hash_step {image : Image} {s : MachineState} (hash : Hash) (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1) s) =
      (evalWithAnswerFn hash
        (Riscv.execute image fuel (writeHash s (hash (hashInput s))))).charge
        (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks := by
  rw [execute_hash fuel hf ht0 hv]
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
  all_goals rfl

#print axioms evaluated_hash_step
end ShrincsGolfCandidate.M167_2832.Machine.Rv
