import VerifierPassingLayer
import VerifierLoadedFuel

/-! Statement and proofs; built by the lead before landing.

At the end of the pair walk of a layer, the evaluated leaf gives a completed leaf state together with
a fixed-HASH run from the pair end state to it, with the ordinary cycles of the leaf cost without its
130-cycle HASH rounds and the number of leaf blocks. -/
namespace Alias29.U2752.Verifier.PairsEnd
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open VerifyPlan (candidate)
set_option autoImplicit false

variable {k : Fin 4} {s u y : MachineState} {h : Hash} {a : Accepted} {l : Fin 4}
  {w : Wire.Sig2752 k} {v : Uniform2752.CountScreen.Draw.Entry l.val}

theorem Done.leaf_run (pe : Done s u y h a w l v) :
    ∃ z, Leaf.Done s y z l
        (evalWithAnswerFn h (Leaf.packet s w l (endpoints h a w l v)).run) ∧
      Unary.Run h y z (Leaf.cost l).steps
        ((Leaf.cost l).cycles - 130 * candidate.leaf l) (candidate.leaf l) := by
  obtain ⟨z,ld,exec⟩ := pe.eval_leaf
  exact ⟨z,ld,(LoadedPath.of_exact exec).2⟩

#print axioms Done.leaf_run
end Alias29.U2752.Verifier.PairsEnd
