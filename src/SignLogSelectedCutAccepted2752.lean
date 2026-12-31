import SignLogSelectedCutAdvance2752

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

theorem accepted (f : Cuts h a w pk P D) : candidate h a w pk = some pk := by
  unfold candidate layers
  rw [f.owner]
  have done : last h a w pk (P 3) = some pk := by
    unfold last dispatch
    rw [f.pass 3]
    exact f.root
  have two := (advance f 2 (last h a w pk)).trans done
  have one := (advance f 1 (lower h a w 2 (last h a w pk))).trans two
  exact (advance f 0 (lower h a w 1 (lower h a w 2 (last h a w pk)))).trans one

#print axioms accepted
end Alias29.U2752.Verifier.Reference.Selected
