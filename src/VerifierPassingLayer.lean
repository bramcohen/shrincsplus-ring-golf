import VerifierLayerRun

/-! Statement and proofs; built by the lead before landing.

At the end of the pair walk of a layer, the leaf entry of the verifier is evaluated with the packet
built from the draw state and the endpoints of the pairs. The evaluation gives the completed leaf
and the exact execution equation from the pair end state, with the answer of the hash kept in the
completed leaf. -/
namespace Alias29.U2752.Verifier.PairsEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open VerifyPlan (candidate)
set_option autoImplicit false

variable {k : Fin 4} {s u y : MachineState} {h : Hash} {a : Accepted} {l : Fin 4}
  {w : Wire.Sig2752 k} {v : Uniform2752.CountScreen.Draw.Entry l.val}

theorem Done.eval_leaf (pe : Done s u y h a w l v) :
    ∃ z, Leaf.Done s y z l
        (evalWithAnswerFn h (Leaf.packet s w l (endpoints h a w l v)).run) ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + (Leaf.cost l).steps) y) =
        (evalWithAnswerFn h (Riscv.execute image fuel z)).charge (Leaf.cost l).cycles
          (candidate.leaf l) :=
  (LayerBudget.atLeaf_entry pe.atLeaf).eval pe.records.fixed h

#print axioms Done.eval_leaf
end Alias29.U2752.Verifier.PairsEnd
