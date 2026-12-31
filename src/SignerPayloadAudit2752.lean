import SignImage2752
import SignerPayloadBlocks2752

namespace Alias29.U2752.Signer

theorem payload_eq_parts : payload =
    Payload.parts.flatMap (fun x => List.ofFn fun i : Fin 256 =>
      BitVec.ofNat 8 (x >>> (8*i.val))) := by
  rfl

#print axioms payload_eq_parts
end Alias29.U2752.Signer
