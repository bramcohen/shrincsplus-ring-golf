import TopTwins
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the twin scan loop exits, the start word of the frame is unchanged. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState} {n : Nat} {base : Word}

theorem Exit.start_word (out : Exit s t n base) {node : Word} (frame : s.getReg .x4 = node) :
    TopSeek.word t node 0 = TopSeek.word s node 0 := by
  have old := out.start
  rw [frame] at old
  rw [← TopSeek.first_eq,← TopSeek.first_eq]
  unfold TopSeek.first
  exact congrArg (BitVec.zeroExtend 64) old

#print axioms Exit.start_word
end Alias29.U2752.TopTwins
