import LeafAllCallPads
import SignEntry2752

/-! Statement and proofs; built by the lead before landing.

The leaf return leaves the packer padding words as the signing entry had them. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem leaf_entry_pads {sk : SecretKey} {msg : Message} {h : Hash} {seed : BitVec 128}
    {z s v L : MachineState} (inv : Signer.Entry.Invocation sk msg z s)
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v L) :
    Signer.Scan.PathWire.SamePads z L :=
  fun i => (call_pads l a i).trans (congrFun inv.mem (Signer.Scan.PathWire.pad i))

#print axioms leaf_entry_pads
end Alias29.U2752.LeafAll
