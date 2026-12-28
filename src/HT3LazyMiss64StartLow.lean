import HT3LazyMiss64Start

/-! Statement and proofs; built by the lead before landing.

The start word of frame 64 at the returned second draw is the installed list address 0x321030, which lies above the heap base 0xb2010. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem miss64_start_low (root : Loaded m h seed ra sp s)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0) :
    0xb2010 ≤ (word f (addr 64) 0).toNat := by
  rw [miss64_start root b]
  decide

#print axioms miss64_start_low
end Alias29.U2752.HT3.Launch.Group.Lazy
