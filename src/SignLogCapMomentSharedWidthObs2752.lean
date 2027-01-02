import SignLogCapMomentSharedWidthCtx2752

/-! A shared stage observation fixes the selected width at any two times.
See docs/reduction/SharedReachedOwnerStage2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp RiscvZkvm.Rv64 Alias29.Contest
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem shared_width_of_obsC {D : Finset Query} {α : Type}
    (sk : SecretKey) (top : OracleComp HashSpec α) (m : Message) (i : ℕ)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (r0 : (D → BitVec 256) → Prop) {g g' : D → BitVec 256} {T T' : ℕ}
    (same : obsC sk top m i r0 T g = obsC sk top m i r0 T' g') :
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    kindAt sub sk tree mark i (m, g) = .shared →
    kindAt sub sk tree mark i (m, g') = .shared →
    widthAt sub sk tree mark i (m, g) = widthAt sub sk tree mark i (m, g') := by
  intro tree mark shared shared'
  have ctx : ctxOf sk top m i r0 g = ctxOf sk top m i r0 g' :=
    congrArg Prod.snd same
  exact shared_width_of_ctx sk top m i tree0 mark0 r0 ctx shared shared'

#print axioms shared_width_of_obsC
end Alias29.U2752.LogCap.Price
