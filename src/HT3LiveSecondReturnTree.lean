import HT3LiveMatchedInsertedTree
import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the tree word is as it was before the pair. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_tree {m : Mode} {h : Hash} {s v t u : MachineState} {base : Word}
    {a : BitVec 256} (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : HT3.Matched.Inserted base t u a 0 1) : u.getMem 0x2008 = v.getMem 0x2008 :=
  (HT3.Matched.Inserted.tree_eq tab.table out).trans b.tree

#print axioms SecondPair.inserted_tree
end Alias29.U2752.HT3.Launch
