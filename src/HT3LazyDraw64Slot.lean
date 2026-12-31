import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

The second record address 0x3c3050 of frame 128 is a valid slot: it lies in the heap area, leaves room for one
record below the upper limit and is aligned to a doubleword. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem draw64_slot : slotOK 0x3c3050 := by
  unfold slotOK
  decide +kernel

#print axioms draw64_slot
end Alias29.U2752.HT3.Launch.Group
