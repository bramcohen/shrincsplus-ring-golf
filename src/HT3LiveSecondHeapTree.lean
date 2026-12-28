import HT3LiveSecondReturnTree
import HT3LaunchLiveHeap2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the tree word is as before the fourth seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.heap_tree {m : Mode} {h : Hash} {s v t u : MachineState} {k : Nat} {base : Word}
    {a : BitVec 256} (f : FourthSeek m h s v k) (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : Matched.Inserted base t u a 0 1) : u.getMem 0x2008 = s.getMem 0x2008 :=
  (b.inserted_tree tab out).trans f.tree

#print axioms SecondPair.heap_tree
end Alias29.U2752.HT3.Launch
