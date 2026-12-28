import HT3LazyComparedTree
import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

The table update after a comparison keeps the tree word: it is unchanged by the update and by the
comparison, since the step word of the frame is not the tree address. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z u : MachineState} {j : Nat} {l r dest : Word} {a : BitVec 256} {p : Nat}

theorem Compared.returned_tree (c : Compared m v z j l r) (hj : j ≤ 824)
    (update : EmptyUpdate z u dest l r a p) : u.getMem 0x2008 = v.getMem 0x2008 :=
  update.tree.trans (c.keep 0x2008 (compare_tree_ne hj).symm)

#print axioms Compared.returned_tree
end Alias29.U2752.HT3.Launch.Group
