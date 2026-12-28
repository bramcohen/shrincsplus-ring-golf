import HT3LaunchLazyLoaded2752
import HT3LazyRightList
import HT3LazyRightStartClean

/-! Statement and proofs; built by the lead before landing.

At the completed right tip of frame 521, the finish word of frame 260 is still the installed list
address 0x4902f0 of the heap layout: it is outside the writes of the right tip and the store before
it, so it is read back from the installed heap. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u f : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem right_finish260 (r : Loaded m h seed ra sp s)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8) :
    word f (addr 260) 4 = 0x4902f0 := by
  obtain ⟨_,_,_,_,x,y,heap,mem⟩ := tip.live.installed r tip.link
  have node := frame_bounds (j := 260) (by omega) (by omega)
  have fields := heap.readback 260 (by omega) (by omega)
  have safe : untouched ([addr 521] ++ rightWrites upperWrites 260)
      (addr 260 + alignToDword (BitVec.ofNat 64 4)) := by
    rw [show alignToDword (BitVec.ofNat 64 4) = 0 by decide]
    exact right_start_clean
  exact (live_word mem 260 4 node.1.align safe).trans
    ((congrArg (BitVec.zeroExtend 64) fields.finish).trans
      Alias29.U2752.HT3.Frames.list260)

#print axioms right_finish260
end Alias29.U2752.HT3.Launch.Group.Lazy
