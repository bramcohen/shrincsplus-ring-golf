import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

After a third return, the tree word is as before the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.tree_word {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) :
    w.getMem 0x2008 = s.getMem 0x2008 :=
  (b.keep 0x2008 (by decide) (by decide)).trans (e.tree.trans a.tree)

#print axioms ThirdReturn.tree_word
end Alias29.U2752.HT3.Launch
