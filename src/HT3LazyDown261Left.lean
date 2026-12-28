import HT3LazyDown261Cursor

/-! Statement and proofs; built by the lead before landing.

From the crossed frame 130 and an open row at frame 261, the descent to frame 522 takes 18 steps: the
continuation seeks at 261 with the middle history, the cursor of frame 261 is fresh, and the descent
keeps the endpoint. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s z x : MachineState} {l ra sp : Word} {seed : BitVec 128}

theorem down261_left (cross : Crossed m s z x (pairWrites 260 ++ upperWrites) 130 l)
    (root : Loaded m h seed ra sp s) (row : openRow (middle upperWrites 130) 261) :
    ∃ y, Steps m.image x 18 18 y ∧ Seeking m s y (middle upperWrites 130) 522 ∧
      TopSeek.Kept x y :=
  cross.next.left root row down261_cursor

#print axioms down261_left
end Alias29.U2752.HT3.Launch.Group
