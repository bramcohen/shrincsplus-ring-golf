import TopSeekRows
import HT3FrameInstall2752

/-! Statement and proofs; built by the lead before landing.

When the first word of a frame is the same in memory, the start word read through the frame address is the
same. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem save_start_word {t u : MachineState} {j : Nat}
    (mem : t.getMem (Frames.addr j) = u.getMem (Frames.addr j)) :
    TopSeek.word t (Frames.addr j) 0 = TopSeek.word u (Frames.addr j) 0 := by
  rw [← TopSeek.first_eq,← TopSeek.first_eq]
  unfold TopSeek.first
  rw [mem]

#print axioms save_start_word
end Alias29.U2752.HT3.Launch.Group
