import Alias29Rv

/-! UNTESTED. One evaluated ordinary step: an instruction that runs from `s` to `t` makes the
evaluated result at fuel `+1` the evaluated result at `t` with the instruction's cycles charged and
no blocks, for arbitrary residual fuel. From `execute_ordinary`. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_ordinary_step {image : Image} {s t : MachineState} {i : Instruction}
    (hash : Hash) (fuel : Nat) (hf : fetch image s = some i) (hs : ordinaryStep s i = some t) :
    evalWithAnswerFn hash (Riscv.execute image (fuel + 1) s) =
      (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge (instructionCycles i) 0 := by
  simp only [execute_ordinary fuel hf hs, evalWithAnswerFn_map]

#print axioms evaluated_ordinary_step
end ShrincsGolfCandidate.M167_2832.Machine.Rv
