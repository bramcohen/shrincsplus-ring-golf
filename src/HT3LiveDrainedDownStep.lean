import HT3LaunchDrain2752

/-! Statement and proofs; built by the lead before landing.

After a kept seek step from the drained state, the step word of the frame is still 2. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Drained.down_step {m : Mode} {s p q y : MachineState} {w : List Word} {j : Nat}
    (d : Drained m s p q w j) (k : TopSeek.Kept q y) :
    TopSeek.word y (Frames.addr j) 24 = 2 := by
  have read (a : Word) : y.getMem a = q.getMem a := congrFun k.mem a
  rw [word, read]
  exact d.step

#print axioms Drained.down_step
end Alias29.U2752.HT3.Launch.Group
