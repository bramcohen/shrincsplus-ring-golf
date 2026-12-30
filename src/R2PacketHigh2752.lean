import Uniform2752MaskClasses

/-! See R2PacketReads2752.md and R2Packets2752.md. -/
noncomputable section
namespace Uniform2752.Reuse.Mask.LogRows
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 600

open ShrincsGolf
open Alias29.U2752.MaskClasses (joinWords joinPacket)
open ShrincsGolfCandidate.S2795.Wire (mkQuery)

private theorem highWords : joinWords 0 0 0 0 0 = joinWords 0 0 0 (2^128) 0 := by
  funext j
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => rfl

theorem join_high_bit : joinPacket 0 0 0 0 0 = joinPacket 0 0 0 (2^128) 0 :=
  congrArg (mkQuery 1 (by decide)) highWords

#print axioms highWords
#print axioms join_high_bit
end Uniform2752.Reuse.Mask.LogRows
end
