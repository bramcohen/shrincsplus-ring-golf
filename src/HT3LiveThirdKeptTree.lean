import HT3LiveThirdReturnTree

/-! Statement and proofs; built by the lead before landing.

After the third seek, the third entry, the third return and a kept seek step, the tree word is as before the third seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.kept_tree {m : Mode} {h : Hash} {s v u w y : MachineState} {j : Nat}
    (a : ThirdSeek m h s v) (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j)
    (kept : TopSeek.Kept w y) : y.getMem 0x2008 = s.getMem 0x2008 := by
  have mem : y.getMem 0x2008 = w.getMem 0x2008 := congrFun kept.mem _
  exact mem.trans (ThirdReturn.tree_word a e b)

#print axioms ThirdReturn.kept_tree
end Alias29.U2752.HT3.Launch
