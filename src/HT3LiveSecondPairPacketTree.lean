import HT3LaunchSecondTable2752

/-! Statement and proofs; built by the lead before landing.

The pair packet word 1 is the tree word of the starting state of the second pair. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem SecondPair.packet_tree {m : Mode} {h : Hash} {s v t : MachineState} {k : Nat}
    (b : SecondPair m h s v t) (f : FourthSeek m h s v k) :
    TopHash.pairWords t 1 = s.getMem 0x2008 := by
  simp only [TopHash.pairWords]
  exact b.tree.trans f.tree

#print axioms SecondPair.packet_tree
end Alias29.U2752.HT3.Launch
