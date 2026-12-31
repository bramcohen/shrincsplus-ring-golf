import EvaluatedPrefixHalt
import InstructionCyclesPositive
import VerificationExecCeilings

/-! UNTESTED. A direct verification budget criterion for hash-free paths that end in the halting
ECALL, rejection included (`x10` may be nonzero). If for every hash and input the verify run is a
`Steps` prefix of ordinary instructions from the initial state, then a halting ECALL (`x5 = 1`), and
the prefix cycles plus the final ECALL cycle fit in the bound, then the cycle limit holds, and the
compression limit holds with no compressions charged at all. A path that queries the hash is not
covered: its HASH ECALLs are not `Steps`. A premise `bound < CYCLE_LIMIT` keeps the fuel sufficient,
using that every step costs at least one cycle. -/

namespace ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

theorem Steps.le_cycles {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) : k ≤ c := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step s t u i k c hf hs _ ih =>
      have := instructionCycles_pos i
      omega

end ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace ShrincsGolf
open OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Every verify run is a hash-free prefix then a halting ECALL costing at most `bound` cycles. -/
def Submission.HaltingPaths (submission : Submission) (bound : Nat) : Prop :=
  ∀ (hash : Hash) (input : Input submission.sizes .verify),
    ∃ (k c : Nat) (t : MachineState),
      Steps (submission.image .verify) (initialState submission .verify input) k c t ∧
      fetch (submission.image .verify) t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ c + 1 ≤ bound

theorem Submission.haltingPaths_result (submission : Submission) {bound : Nat}
    (hb : bound < CYCLE_LIMIT) (h : submission.HaltingPaths bound) (hash : Hash)
    (input : Input submission.sizes .verify) :
    (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
      (initialState submission .verify input))).cycles ≤ bound ∧
    (evalWithAnswerFn hash (Riscv.execute (submission.image .verify) CYCLE_LIMIT
      (initialState submission .verify input))).compressions = 0 := by
  obtain ⟨k, c, t, hs, hf, h5, hc⟩ := h hash input
  have hk := Steps.le_cycles hs
  have e := evaluated_prefix_halt hs hash (CYCLE_LIMIT - 1 - k) hf h5
  rw [show CYCLE_LIMIT - 1 - k + 1 + k = CYCLE_LIMIT by omega] at e
  rw [e]
  exact ⟨hc, rfl⟩

theorem Submission.verificationCycles_of_haltingPaths (submission : Submission) {C : Nat}
    (hC : C < CYCLE_LIMIT) (h : submission.HaltingPaths C) : submission.VerificationCycles C := by
  rw [Submission.verificationCycles_iff_execute]
  intro hash input
  exact (Submission.haltingPaths_result submission hC h hash input).1

theorem Submission.verificationCompression_of_haltingPaths (submission : Submission)
    (hs : submission.sizes.signature = 2753) (h : submission.HaltingPaths (CYCLE_LIMIT - 1)) :
    submission.VerificationCompressionLimit := by
  rw [Submission.verificationCompressionLimit_iff_execute submission hs]
  intro hash input
  have hb : CYCLE_LIMIT - 1 < CYCLE_LIMIT := by unfold CYCLE_LIMIT; omega
  rw [(Submission.haltingPaths_result submission hb h hash input).2]
  exact Nat.zero_le _

#print axioms Submission.verificationCycles_of_haltingPaths
end ShrincsGolf

-- rss41001
