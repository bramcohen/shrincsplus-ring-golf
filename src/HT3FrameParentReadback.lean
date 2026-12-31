import HT3FrameAddrRoundtrip
import HT3FrameRead2752

/-! Statement and proofs; built by the lead before landing.

The parent field of an installed frame, read as a word of 32 bits and extended to 64 bits, is the address
of the parent frame. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s : MachineState} {j : Nat}

theorem Fields.parent_readback (fields : Frames.Fields j s) (hj : j < 824) :
    (s.getWord32 (addr j + 20)).zeroExtend 64 = addr (j/2) :=
  (congrArg (BitVec.zeroExtend 64) fields.parent).trans (addr_roundtrip (j := j/2) (by omega))

#print axioms Fields.parent_readback
end Alias29.U2752.HT3.Frames
