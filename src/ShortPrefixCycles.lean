import EvaluatedExecuteMono
import EvaluatedSplitBudget

/-! UNTESTED. From a short verification cycle bound at 550601 steps, every prefix within 550601
steps respects the same cap (monotonicity in the fuel), and the continuation from an unfinished
prefix is bounded by the residual `550600 - prefix cycles` (`split_cycles_le_iff` with `K = 550600`
at total fuel `a + (550601 - a)`). -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem prefix_cycles_le_of_short (image : Image) (hash : Hash) (s : MachineState) (a : Nat)
    (ha : a ≤ 550601)
    (h : (evalWithAnswerFn hash (Riscv.execute image 550601 s)).cycles ≤ 550600) :
    (evalWithAnswerFn hash (Riscv.execute image a s)).cycles ≤ 550600 := by
  have hm := (evaluated_execute_mono image hash a s (550601 - a)).1
  rw [Nat.add_sub_cancel' ha] at hm
  exact hm.trans h

theorem continuation_cycles_le_of_short (image : Image) (hash : Hash) (s : MachineState)
    (a : Nat) (ha : a ≤ 550601)
    (h : (evalWithAnswerFn hash (Riscv.execute image 550601 s)).cycles ≤ 550600)
    (hu : (evalWithAnswerFn hash (Riscv.execute image a s)).exit = .unfinished) :
    (evalWithAnswerFn hash (Riscv.execute image (550601 - a)
      (evalWithAnswerFn hash (Riscv.execute image a s)).state)).cycles ≤
        550600 - (evalWithAnswerFn hash (Riscv.execute image a s)).cycles := by
  have hs := (split_cycles_le_iff image hash a s (550601 - a) 550600).1
    (by rw [Nat.add_sub_cancel' ha]; exact h)
  exact hs.2 hu

#print axioms continuation_cycles_le_of_short
end ShrincsGolfCandidate.M167_2832.Machine.Rv
