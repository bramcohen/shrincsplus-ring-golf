import HT3LiveTwinExitKeep
import HT3LiveTipTreeApart
import HT3LaunchFourthStore2752

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the tree word at 0x2008 is as before the fresh entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_tree {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) : x.getMem 0x2008 = v.getMem 0x2008 := by
  have kept : x.getMem 0x2008 = u.getMem 0x2008 := by
    refine out.keep_other _ ?_ ?_ (fun i hi => absurd hi (Nat.not_lt_zero i))
    · rw [e.frame]
      exact Group.tip_tree_ne (j := 515) (by decide)
    · rw [e.slot]; decide
  exact kept.trans e.tree

#print axioms FreshEntry.fourth_exit_tree
end Alias29.U2752.HT3.Launch
