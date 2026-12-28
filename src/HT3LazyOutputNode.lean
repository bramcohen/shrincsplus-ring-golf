import HT3LaunchLazyTable2752

/-! Statement and proofs; built by the lead before landing.

The node link of the output, the doubleword at the frame of the node plus 16, is not touched by the
two writes of the pair call at the frame of the node and at its state word: it is untouched for the
extended list of writes. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

variable {u : MachineState} {w : List Word} {j n p : Nat}

theorem Output.node_after (o : Output u w j n p) :
    untouched (addr j :: (addr j + 24) :: w) (addr j + 16) := by
  have nd := o.node
  unfold untouched at nd ⊢
  obtain ⟨lo,hi,ne⟩ := nd
  refine ⟨lo,hi,?_⟩
  simp only [List.mem_cons, not_or] at ne ⊢
  obtain ⟨n1,n2,n3⟩ := ne
  refine ⟨n1,n2,?_,?_,n3⟩
  · intro e
    have e' : addr j + 16 = addr j + 0#64 := by rw [BitVec.add_zero]; exact e
    exact absurd ((BitVec.add_right_inj _).mp e') (by decide)
  · intro e
    exact absurd ((BitVec.add_right_inj _).mp e) (by decide)

#print axioms Output.node_after
end Alias29.U2752.HT3.Launch.Group.Lazy
