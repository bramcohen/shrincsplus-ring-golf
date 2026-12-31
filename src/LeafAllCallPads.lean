import LeafAllCallSpanLow
import SignPathPads

/-! Statement and proofs; built by the lead before landing.

The control area call and the sign-mode leaf subroutine leave the packer's padding words unchanged. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem call_pads {h : Hash} {seed : BitVec 128} {s v t : MachineState}
    (l : TopCall.Leaves 0x5808 s v) (a : Returned .sign h seed v t) :
    Signer.Scan.PathWire.SamePads s t :=
  Signer.Scan.PathWire.same_of_range fun _ lo hi => call_span_low l a (by omega) hi

#print axioms call_pads
end Alias29.U2752.LeafAll
