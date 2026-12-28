import HT3LaunchLazy1282752

/-! Statement and proofs; built by the lead before landing.

At the resumed second draw the list end of frame 128 is the installed 0x3c3050, so one more record of
64 bytes still fits below the heap limit. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s x y u : MachineState}

theorem spare128 (d : Return256 m h s x y u) : (word u (addr 128) 4).toNat + 64 ≤ 0x830000 := by
  rw [d.waiting.finish]
  decide

#print axioms spare128
end Alias29.U2752.HT3.Launch.Group.Lazy
