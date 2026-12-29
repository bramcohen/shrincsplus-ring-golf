import HT3LaunchInsert1282752

/-! Statement and proofs; built by the lead before landing.

The pair packet word 1 is the tree word of the earlier state. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem pair_words_tree {m : Mode} {s u w : MachineState}
    (live : LiveHeap s u changes128)
    (p : SiblingPair m u w (Frames.addr 128) 0x48f450 0x48f7f8) :
    TopHash.pairWords w 1 = s.getMem 0x2008 := by
  simp only [TopHash.pairWords]
  exact (p.keep 0x2008 (by decide)).trans live.tree

#print axioms pair_words_tree
end Alias29.U2752.HT3.Launch
