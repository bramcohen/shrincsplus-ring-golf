import HT3LaunchThird2752
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

The third seek state reads every safe aligned frame word as the earlier state does. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdSeek.frame_word {m : Mode} {h : Hash} {s v : MachineState} (f : ThirdSeek m h s v)
    (p : Word) (off : Nat) (al : p.toNat % 8 = 0)
    (safe : thirdSafe (p + alignToDword (BitVec.ofNat 64 off))) :
    TopSeek.word v p off = (s.getWord32 (p + BitVec.ofNat 64 off)).zeroExtend 64 := by
  rw [← TopSeek.word_eq_getWord32 al]
  unfold TopSeek.word
  rw [f.keep _ safe]

#print axioms ThirdSeek.frame_word
end Alias29.U2752.HT3.Launch
