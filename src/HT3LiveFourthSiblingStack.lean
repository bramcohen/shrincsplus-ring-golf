import HT3LiveFourthExitKeptStack
import HT3LaunchSibling2752

/-! Statement and proofs; built by the lead before landing.

After the fourth fresh entry, the twin scan exit, a kept seek step and a sibling pair at frame 257, the stack register is as before the fresh entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_sibling_stack {m : Mode} {h : Hash} {v u x y w : MachineState}
    {a : BitVec 256} {base l r : Word}
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (kept : TopSeek.Kept x y)
    (b : SiblingPair m y w (Frames.addr 257) l r) :
    w.getReg .x2 = v.getReg .x2 :=
  (b.regs .x2 (by decide)).trans (e.fourth_exit_kept_stack out kept)

#print axioms FreshEntry.fourth_sibling_stack
end Alias29.U2752.HT3.Launch
