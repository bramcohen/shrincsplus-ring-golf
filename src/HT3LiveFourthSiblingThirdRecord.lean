import HT3LiveThirdRecordMove
import HT3LiveThirdRecordSafe
import HT3LiveFourthResumeSafe

/-! Statement and proofs; built by the lead before landing.

After the fourth fresh entry, the twin scan exit, a kept seek step and a sibling pair at frame 257, the third record still holds. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FourthSeek.sibling_third_record {m : Mode} {h : Hash} {s v u x y w : MachineState} {k : Nat}
    {a : BitVec 256} {base l r : Word}
    (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x y)
    (b : SiblingPair m y w (Frames.addr 257) l r) :
    ThirdRecord w (thirdAnswer h s) := by
  have keep := e.fourth_resume_safe out kept b
  exact f.record.move (keep _ (third_record_safe _ (by decide)))
    (keep _ (third_record_safe _ (by decide)))
    (keep _ (third_record_safe _ (by decide)))
    (keep _ (third_record_safe _ (by decide)))

#print axioms FourthSeek.sibling_third_record
end Alias29.U2752.HT3.Launch
