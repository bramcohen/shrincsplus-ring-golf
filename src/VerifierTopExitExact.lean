import VerifierBudgetFrames
import VerifierPathFull2752

/-! Statement and proofs; built by the lead before landing.

At the last tree of the verifier, the field 139, the token of the digest at the address 4384 and the
stored public key are those of the layer invariant. With the inputs of the tree head, the execution
with any sufficient fuel ends in the outcome of the final report of the climb and the key
comparison. -/
namespace Alias29.U2752.Verifier.LayerBudget
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Alias29.Images.Startup (Node)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

variable {z s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {pk : PublicKey}

theorem After.exit_outcome (d : After z pk a w 3 s) {lf tree : Word} {x y : Node}
    (inp : TreeHead.Inputs s lf tree x y) (h : Hash) (fuel : ℕ) :
    let out := PathFull.top h w lf tree x y (Uniform2752.Digest.layout a).2 pk
    PathFull.Outcome pk out (evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) s)) := by
  obtain ⟨u,v,m,keep⟩ := d.metadata
  exact PathFull.terminal d.tree inp d.records.fixed.quotient
    (by rw [keep 4384 (by decide) (by decide),m.token]) d.key h fuel

#print axioms After.exit_outcome
end Alias29.U2752.Verifier.LayerBudget
