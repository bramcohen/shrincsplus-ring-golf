import HT3LazyMiss64Finish

/-! Statement and proofs; built by the lead before landing.

The finish word of frame 64 at the returned second draw is the installed list address 0x321030, so one more record of 64 bytes still fits below the heap limit. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem miss64_spare (root : Loaded m h seed ra sp s)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0) :
    (word f (addr 64) 4).toNat + 64 ≤ 0x830000 := by
  rw [miss64_finish root b]
  decide

#print axioms miss64_spare
end Alias29.U2752.HT3.Launch.Group.Lazy
