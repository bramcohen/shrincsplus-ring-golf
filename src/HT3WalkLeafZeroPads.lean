import HT3WalkLeafClear
import SignPathTriples

/-! Statement and proofs; built by the lead before landing.

After the leaf return, every packer padding word is still zero. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem leaf_zero_pads {sk : SecretKey} {msg : Message} {h : Hash} {seed : BitVec 128}
    {z s v L : MachineState} (inv : Signer.Entry.Invocation sk msg z s)
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v L) :
    Signer.Scan.PathWire.ZeroPads L := by
  intro i
  have n := Signer.Scan.PathWire.pad_nat i
  have b := i.isLt
  exact packer_clear inv l a (by omega) (by omega)

#print axioms leaf_zero_pads
end Alias29.U2752.LeafAll
