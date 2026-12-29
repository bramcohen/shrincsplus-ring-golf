import HT3LiveFourthExitTree
import HT3LiveSiblingResumeRead

/-! Statement and proofs; built by the lead before landing.

After the fourth fresh entry, the twin scan exit, a kept seek step and a sibling pair at frame 257, the tree word at 0x2008 is as before the fresh entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_sibling_tree {m : Mode} {h : Hash} {v u x y w : MachineState}
    {a : BitVec 256} {base l r : Word}
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x y)
    (b : SiblingPair m y w (Frames.addr 257) l r) :
    w.getMem 0x2008 = v.getMem 0x2008 :=
  (b.resume_read kept 0x2008 (by decide +kernel)).trans (e.fourth_exit_tree out)

#print axioms FreshEntry.fourth_sibling_tree
end Alias29.U2752.HT3.Launch
