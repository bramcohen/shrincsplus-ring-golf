import HT3Launch2752
import TopTwins

/-! Statement and proofs; built by the lead before landing.

After the twin scan loop of the seek code exits with mode zero, the program counter is at instruction 18
of the seek code. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 16000

variable {s t : MachineState} {n : Nat}

theorem Exit.seek_pc {m : LeafMark.Mode} (out : Exit s t n (HT3.Launch.seek m + 0x238))
    (zero : s.getReg .x7 = 0) : t.pc = TopSeek.loc (HT3.Launch.seek m) 18 := by
  rw [out.pc,TopTwins.target,zero,if_pos rfl]
  cases m <;> rfl

#print axioms Exit.seek_pc
end Alias29.U2752.TopTwins
