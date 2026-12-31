import VerifierLayerRun
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
theorem limits_proved (kg sg : Image) :
  let s := submission kg sg image
  s.VerificationCycles 502029 ∧
  502029 ≤ s.sizes.signature * VERIFICATION_CYCLES_PER_BYTE ∧
  s.VerificationCompressionLimit ∧
  ∀ (h : Hash) (input : ShrincsGolf.Input s.sizes .verify),
    (evalWithAnswerFn h (s.run .verify input)).cycles < CYCLE_LIMIT :=
 limits (remaining_proved kg sg)
end Alias29.U2752.Verifier.LayerBudget
