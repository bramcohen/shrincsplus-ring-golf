import HT3ParentTree
import LeafAllCallIndex

/-! Statement and proofs; built by the lead before landing.

With the incoming index register zero, the tree word at 0x2008 is zero after the call, the leaf return and the first parent. -/
namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem parent_tree {h : Hash} {seed : BitVec 128} {s v t u w : MachineState}
    (call : TopCall.Leaves 0x5808 s v) (leaves : Returned .sign h seed v t)
    (tree : u.getMem 0x2008 = t.getMem 0xb2008) (parent : HT3.FirstEntry.Parent u w)
    (zero : s.getReg .x11 = 0) : w.getMem 0x2008 = 0 :=
  (parent.tree_word tree).trans ((call_index call leaves).trans zero)

#print axioms parent_tree
end Alias29.U2752.LeafAll
