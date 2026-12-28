import TopTwins
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

After the twin scan loop exits, the end word of the frame is the saved slot plus 32. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

variable {s t : MachineState} {n : Nat} {base : Word}

theorem Exit.finish_word (out : Exit s t n base) {node : Word} (frame : s.getReg .x4 = node) :
    (TopSeek.word t node 4).toNat = (s.getReg .x8).toNat + 32 := by
  have last := out.newEnd
  rw [frame] at last
  change (extractWord32 (t.getMem (node + 0#64)) 1).zeroExtend 64 |>.toNat = _
  rw [BitVec.add_zero,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide)]
  exact last

#print axioms Exit.finish_word
end Alias29.U2752.TopTwins
