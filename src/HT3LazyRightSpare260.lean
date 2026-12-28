import HT3LazyRightFinish260

/-! Statement and proofs; built by the lead before landing.

At the completed right tip of frame 521, one more record of 64 bytes still fits below the heap limit
after the installed finish word 0x4902f0 of frame 260. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem right_spare260 (r : Loaded m h seed ra sp s)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8) :
    (word f (addr 260) 4).toNat + 64 ≤ 0x830000 := by
  rw [right_finish260 r tip]
  decide

#print axioms right_spare260
end Alias29.U2752.HT3.Launch.Group.Lazy
