import HT3LaunchGroupFields2752

/-! Statement and proofs; built by the lead before landing.

The list address 0x4bc960 of frame 522 is a valid slot: it lies in the heap area, leaves room for one
record below the upper limit and is aligned to a doubleword. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem tip522_slot : slotOK 0x4bc960 := by
  unfold slotOK
  decide +kernel

#print axioms tip522_slot
end Alias29.U2752.HT3.Launch.Group
