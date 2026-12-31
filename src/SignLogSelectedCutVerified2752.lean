import SignLogSelectedCutAccepted2752

namespace Alias29.U2752.Verifier.Reference.Selected
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.U2752.Signer.Scan.PathWire.Selected (Offer TypedAt Tail witness)
open Uniform2752.Digest (Accepted)
open Keygen.RootPackets (Pair)
open Descriptors (profileIndex)
open FirstPlain (bits)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

variable {h : Hash} {m : Message} {pk : PublicKey} {a : Accepted}
    {w : Wire.Sig2752 (profileIndex a)} {s y : MachineState} {r : Nat} {sa : Salt}

variable {P : Fin 4 → Pair} {D : (l : Fin 4) → Uniform2752.CountScreen.Draw.Entry l.val}

theorem verified (f : Cuts h a w pk P D) (reply : h (msg w.salt.val m) = a.val) :
    (evalWithAnswerFn h (images2752.run .verify (m,pk,Wire.pack w))).output = some () :=
  ((Decoded.result ⟨a,w,reply⟩ pk).1).mpr (accepted f)

#print axioms verified
end Alias29.U2752.Verifier.Reference.Selected
