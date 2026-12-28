import HT3LazyRightStart32
import HT3LazyDown261Left

/-! Statement and proofs; built by the lead before landing.

After the frame-521 tip, the crossing of frame 130 with the original frame-260 start word and the
18-step descent to the seek of frame 522, the three reads pending at frame 130 are the concrete ones
at the installed list address 0x4902f0: the start word of frame 260 at the tip is that address
(`right_start32`) and the descent keeps the pending record. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s u f z x y : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem down261_waiting130 (root : Loaded m h seed ra sp s)
    (tip : Tip m h s u f (rightWrites upperWrites 260) 521 0x4bc7f8)
    (cross : Crossed m s z x (pairWrites 260 ++ upperWrites) 130 (word f (addr 260) 0))
    (kept : TopSeek.Kept x y) : Waiting y 130 0x4902f0 0 := by
  have start := right_start32 root tip
  rw [start] at cross
  exact cross.pending.descend kept

#print axioms down261_waiting130
end Alias29.U2752.HT3.Launch.Group.Lazy
