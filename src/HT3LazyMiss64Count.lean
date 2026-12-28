import HT3LazyMiss64Start
import HT3LazyMiss64Finish

/-! Statement and proofs; built by the lead before landing.

The start and finish words of frame 64 at the returned second draw are the same installed list address, so the count of entries between them is zero. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem miss64_count (root : Loaded m h seed ra sp s)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0) :
    (word f (addr 64) 0).toNat + 32 * 0 = (word f (addr 64) 4).toNat := by
  rw [miss64_start root b,miss64_finish root b]
  decide

#print axioms miss64_count
end Alias29.U2752.HT3.Launch.Group.Lazy
