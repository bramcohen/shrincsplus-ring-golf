import EvaluatedPrefixHalt

/-! UNTESTED. Changing the residual fuel preserves the result of a completed `Steps` prefix
followed by the halting ECALL. Both fuels `f + 1 + k` give the same evaluated result, by
`evaluated_prefix_halt`. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem evaluated_prefix_halt_stable {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) (hash : Hash) (f g : Nat)
    (hf : fetch image t = some (.base .ECALL)) (ht0 : t.getReg .x5 = 1#64) :
    evalWithAnswerFn hash (Riscv.execute image (f + 1 + k) s) =
      evalWithAnswerFn hash (Riscv.execute image (g + 1 + k) s) :=
  (evaluated_prefix_halt h hash f hf ht0).trans (evaluated_prefix_halt h hash g hf ht0).symm

#print axioms evaluated_prefix_halt_stable
end ShrincsGolfCandidate.M167_2832.Machine.Rv
