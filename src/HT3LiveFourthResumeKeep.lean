import HT3LiveSiblingResumeRead
import HT3LiveEmptyExitMemory
import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

After the fourth fresh entry, the twin scan exit, a kept seek step and a sibling pair at frame 257, every word but frame 515 and the step word of frame 257 is as before the exit. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_resume_keep {m : Mode} {h : Hash} {v u x y w : MachineState}
    {a : BitVec 256} {base l r : Word}
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x y)
    (b : SiblingPair m y w (Frames.addr 257) l r) :
    ∀ p, p ≠ Frames.addr 515 → p ≠ Frames.addr 257 + 24 → w.getMem p = u.getMem p :=
  fun p n1 n2 => (b.resume_read kept p n2).trans
    (out.zero_exit_mem p (by rw [e.frame]; exact n1))

#print axioms FreshEntry.fourth_resume_keep
end Alias29.U2752.HT3.Launch
