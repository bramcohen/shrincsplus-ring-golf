import Alias29Cycles
import VerificationResidual

/-! Verification arithmetic for the 2,752-byte target. The bounds on machine runs
remain premises and must cover malformed inputs as well as successful executions. -/

namespace Alias29.U2752
open ShrincsGolf OracleComp

def size : Sizes := ⟨2752⟩

theorem legal : size.Valid := by decide

/-- The greatest allowed integer count, rounded down only after the multiplication. -/
theorem compression_limit_iff (blocks : Nat) :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * blocks ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * size.signature ↔ blocks ≤ 2257 := by
  change 5024 * blocks ≤ 11340992 ↔ blocks ≤ 2257
  omega

/-- This uses the existing ordinary-cycle envelope. Only the compression total changes. -/
def cycleBound : Nat := Cycles.verifyAux + ORACLE_QUERY_RISCV_CYCLES * 2257

theorem verification :
    Cycles.verifyAux = 249504 ∧ cycleBound = 542914 ∧
    cycleBound + 7486 = size.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    cycleBound ≤ size.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    cycleBound < CYCLE_LIMIT := by decide +kernel

/-- Apply the envelope at the machine boundary, including rejected and faulting runs. -/
theorem of_run_bounds (s : Submission) (hs : s.sizes = size)
    (bounds : ∀ (h : Hash) (input : Input s.sizes .verify),
      let r := evalWithAnswerFn h (Riscv.execute (s.image .verify) CYCLE_LIMIT
        (initialState s .verify input))
      r.compressions ≤ 2257 ∧ r.residual ≤ Cycles.verifyAux) :
    s.VerificationCycles cycleBound ∧
    cycleBound ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
    s.VerificationCompressionLimit ∧
    ∀ (h : Hash) (input : Input s.sizes .verify),
      (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT := by
  have hc : s.VerificationCycles cycleBound := by
    rw [s.verificationCycles_iff_residual]
    intro h input
    exact Nat.add_le_add (bounds h input).2
      (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES (bounds h input).1)
  obtain ⟨_, _, _, limit, below⟩ := verification
  refine ⟨hc, hs.symm ▸ limit, ?_, ?_⟩
  · intro h input
    rw [s.run_compressions, congrArg Sizes.signature hs, compression_limit_iff]
    exact (bounds h input).1
  · intro h input
    exact lt_of_le_of_lt (hc h input) below

#print axioms legal
#print axioms compression_limit_iff
#print axioms verification
#print axioms of_run_bounds
end Alias29.U2752
