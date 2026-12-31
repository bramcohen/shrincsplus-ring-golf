import HT3FrameRead2752

/-! Statement and proofs; built by the lead before landing.

The readback fields of frame 521 hold the header word 0x93100 at offset 32. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 16000

theorem Fields.header_521 {t : MachineState} (f : Fields 521 t) :
    t.getMem (addr 521 + 32) = 0x93100 := by
  rw [f.header]
  decide +kernel

#print axioms Fields.header_521
end Alias29.U2752.HT3.Frames
