import HT3LaunchEmptyRead2752
import HT3FrameInstall2752
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After an empty update whose returned frame register is the address of frame j, the first word of that
frame is the destination of the update. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {z u : MachineState} {j : Nat} {dest l r : Word} {a : BitVec 256} {p : Nat}

theorem EmptyUpdate.frame_start (update : EmptyUpdate z u dest l r a p)
    (frame : u.getReg .x4 = Frames.addr j) : TopSeek.word u (Frames.addr j) 0 = dest := by
  have h := update.start
  rw [TopHash.start,frame] at h
  rw [← TopSeek.first_eq]
  exact h

#print axioms EmptyUpdate.frame_start
end Alias29.U2752.HT3.Launch
