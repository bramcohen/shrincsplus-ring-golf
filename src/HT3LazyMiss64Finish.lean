import HT3LaunchLazyLoaded2752
import HT3LazyMiss64List
import HT3LazyMiss64StartClean

/-! Statement and proofs; built by the lead before landing.

At the returned second draw of frame 128, the finish word of frame 64 is still the installed list address 0x321030: it is outside the parent stores of frame 128 and the refilled writes, so it is read back from the installed heap. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u t v f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem miss64_finish (root : Loaded m h seed ra sp s)
    (b : Returned m h s u t v f draw128 refilledWrites 1 16 0) :
    word f (addr 64) 4 = 0x321030 := by
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := b.live.installed root b.link
  have node := frame_bounds (j := 64) (by omega) (by omega)
  have fields := heap.readback 64 (by omega) (by omega)
  have safe : untouched (addr draw128.j :: (addr draw128.j + 24) :: refilledWrites)
      (addr 64 + alignToDword (BitVec.ofNat 64 4)) := by
    rw [show alignToDword (BitVec.ofNat 64 4) = 0 by decide]
    exact miss64_start_clean
  exact (live_word mem 64 4 node.1.align safe).trans
    ((congrArg (BitVec.zeroExtend 64) fields.finish).trans
      Alias29.U2752.HT3.Frames.miss64_list)

#print axioms miss64_finish
end Alias29.U2752.HT3.Launch.Group.Lazy
