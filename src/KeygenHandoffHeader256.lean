import KeygenHandoffUntouched

/-! Statement and proofs; built by the lead before landing.

At an h-free keygen handoff, the header word of frame 256 is 0x3200, read from the installed table. -/
namespace Alias29.U2752.KeygenPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Frames (addr)
set_option autoImplicit false
set_option maxRecDepth 16000

theorem Handoff0.header256 {sk : SecretKey} {s : MachineState} (a : Handoff0 sk s) :
    s.getMem (addr 256 + 32) = 0x3200 := by
  obtain ⟨_,_,heap,keep⟩ := Handoff0.untouched a
  rw [keep (addr 256 + 32) (by decide) (by decide) (by decide) (by decide)]
  exact (heap.readback 256 (by decide) (by decide)).header

#print axioms Handoff0.header256
end Alias29.U2752.KeygenPath
