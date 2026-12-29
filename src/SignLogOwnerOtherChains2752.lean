import SignLogOwnerPairedEntry2752

/-! Only a distinct terminal is needed to preserve another chain.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.LogHeads.Append (Chain Accept pointer other_link)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {s t u v : MachineState} {p q d : Word} {xs ys : List Word}

theorem untouched (chain : Chain s p ys d) (valid : accessValid q 4 = true)
    (zero : pointer s q = 0) (apart : q ≠ d) (w : BitVec 32) :
    Chain (s.setWord32 q w) p ys d := by
  induction chain with
  | nil atHead read =>
    exact .nil atHead ((other_link valid atHead apart w).trans read)
  | @cons a x e zs atHead read node tail ih =>
    have ne : q ≠ a := by
      intro eq
      subst a
      exact node.nonzero (read.symm.trans zero)
    exact .cons atHead ((other_link valid atHead ne w).trans read) node (ih apart)

theorem Appended.other (out : Appended s t u v q xs)
    {b : Word} (l : Chain s b xs q) (r : Chain t b xs q)
    (first : Chain s p ys d) (second : Chain t p ys d) (apart : q ≠ d) :
    Chain u p ys d ∧ Chain v p ys d := by
  by_cases ok : Accept s xs 256
  · obtain ⟨w,lu,rv⟩ := out.saved ok
    exact ⟨(untouched first l.terminal.1 l.terminal.2 apart w).keep lu,
      (untouched second r.terminal.1 r.terminal.2 apart w).keep rv⟩
  obtain ⟨lu,rv⟩ := out.miss ok
  exact ⟨first.keep lu,second.keep rv⟩

#print axioms untouched
#print axioms Appended.other
end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
