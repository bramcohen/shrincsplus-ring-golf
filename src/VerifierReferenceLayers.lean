import VerifierReferenceLayer
import VerifierTopExitExact

/-! Compute the candidate public key from the digest and typed
signature, starting with the ordered owner labels. The same input
profile determines every path and every block count. -/
namespace Alias29.U2752.Verifier.Reference
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Digest (Accepted)
open Descriptors (profileIndex)
open Keygen.RootPackets (Pair)
open LayerBudget (Before charges four)
open PathBudget (treeBlocks)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

def last (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (pk : PublicKey)
    (p : Pair) : Option PublicKey :=
  dispatch h a w 3 p fun c =>
    (PathFull.top h w c.lf c.tree c.leaf c.sibling (Uniform2752.Digest.layout a).2 pk).value

def layers (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (pk : PublicKey) :=
  lower h a w 0 (lower h a w 1 (lower h a w 2 (last h a w pk)))

def candidate (h : Hash) (a : Accepted) (w : Wire.Sig2752 (profileIndex a)) (pk : PublicKey) :=
  layers h a w pk (LoadedPath.labels a w h)

variable {h : Hash} {s : MachineState} {a : Accepted} {w : Wire.Sig2752 (profileIndex a)}
  {p : Pair} {pk : PublicKey}
  {kg sg : Image} {input : ShrincsGolf.Input size .verify}

private theorem finish {out : PathFull.Report PublicKey}
    (run : ∀ fuel, PathFull.Outcome pk out
      (evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) s)))
    (limit : PathFull.Limits (profileIndex a) 3 out) :
    Finishes h s pk out.value (treeBlocks (profileIndex a) 3) := by
  refine ⟨out.steps,fun fuel => ?_⟩
  have e := run fuel
  exact ⟨e.success,e.failure,e.status,
    fun ok => e.compressions.trans (limit.full (by rw [ok]; simp))⟩

theorem last_run
    (d : Before (initialState (submission kg sg image) .verify input) input.2.1 a w 3 s)
    (r : Order.PairAt s p) :
    Finishes h s input.2.1 (last h a w input.2.1 p) (charges (profileIndex a) 3) := by
  unfold last
  refine dispatch_run (n := treeBlocks (profileIndex a) 3) d r _ ?_
  intro t c atTree pos
  exact finish (a := a) (out := PathFull.top h w c.lf c.tree c.leaf c.sibling
      (Uniform2752.Digest.layout a).2 input.2.1)
    (atTree.exit_outcome pos h)
    (PathFull.top_limits h w c.lf c.tree c.leaf c.sibling (Uniform2752.Digest.layout a).2 input.2.1)

theorem layers_run
    (d : Before (initialState (submission kg sg image) .verify input) input.2.1 a w 0 s)
    (r : Order.PairAt s p) :
    Finishes h s input.2.1 (layers h a w input.2.1 p) (four (charges (profileIndex a))) := by
  refine lower_run (i := 0) d r _ ?_
  intro _ _ e q
  refine lower_run (i := 1) e q _ ?_
  intro _ _ f b
  exact lower_run (i := 2) f b _ (fun _ _ g y => last_run g y)

theorem from_draw
    (d : LoadedPath.AtDraw (initialState (submission kg sg image) .verify input) s input a w h) :
    Finishes h s input.2.1 (candidate h a w input.2.1) (four (charges (profileIndex a))) :=
  layers_run (LayerBudget.start d) d.pair

#print axioms last_run
#print axioms layers_run
#print axioms from_draw
end Alias29.U2752.Verifier.Reference
