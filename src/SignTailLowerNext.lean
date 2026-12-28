import SignTailHandoffSource
import VerifierPathFullLower

/-! Statement and proofs; built by the lead before landing.

A successful lower climb of the verifier on the signature issued by the signer, followed by the
handoff whose residue matches the lower node of the signer, reports exactly the ordered child pair of
the climbed node and its reconstructed sibling. The verifier then continues to the next draw with
that pair and executes the report with its original costs. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.Records
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open HT3 (value)
open Lower (Layer Pairs)
open PathWire (profile)
open Alias29.Images.Startup (Node)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem lower_next {p : Place} {a' : BitVec 256} {old d s : MachineState}
    (f : Records p a' old d s) {r : Nat} {ps : Pairs} {sig : Wire.Sig2752 (profile p)}
    (src : f.Sources r ps sig.path) (a b : Fin 2)
    (hk : profile p = ⟨a.val + 2 * b.val, by omega⟩) (i : Fin 3) (l : Lower.Layer)
    (hl : PathWire.lowerGroup l = i.succ.castSucc)
    {v : MachineState} {lf tree : Word} {X Y : Node} (h : Hash)
    (tr : Verifier.PathBudget.Tree v sig i.castSucc) (inp : Verifier.TreeHead.Inputs v lf tree X Y)
    {z : Node} (ok : (Verifier.PathFull.climb h sig i.castSucc lf tree X Y).value = some z)
    (label : z.toNat % 2^120 % Wire.pathMod (profile p) (Verifier.PathBudget.handoff (profile p) i.succ) =
      (let y := PathWire.lowerNode p l (f.prior.earlier.pairs l) (f.prior.earlier.lowerIn l) 0
       value y.1 y.2) % 2^120 %
        Wire.pathMod (profile p) (Verifier.PathBudget.handoff (profile p) i.succ)) :
    (Verifier.PathFull.lower h sig i lf tree X Y).value =
      some (Verifier.PathLast.children sig i z (Verifier.PathFull.direction (profile p) i.castSucc lf)) ∧
    ∃ t, Verifier.PathFull.Next v t sig i
        (Verifier.PathLast.children sig i z (Verifier.PathFull.direction (profile p) i.castSucc lf)) ∧
      Verifier.Unary.Run h v t (Verifier.PathFull.lower h sig i lf tree X Y).steps
        (Verifier.PathFull.lower h sig i lf tree X Y).ordinary
        (Verifier.PathFull.lower h sig i lf tree X Y).blocks := by
  have low := (f.handoff_lower src a b hk i l hl z label).1
  have val : (Verifier.PathFull.lower h sig i lf tree X Y).value =
      some (Verifier.PathLast.children sig i z
        (Verifier.PathFull.direction (profile p) i.castSucc lf)) := by
    unfold Verifier.PathFull.lower
    refine (Verifier.PathFull.Report.finish_iff _ _ _).2 ⟨z,ok,?_⟩
    unfold Verifier.PathFull.handoff
    rw [if_pos low]
  obtain ⟨t,nx,run⟩ := ((Verifier.PathFull.lower_run tr inp h).1 _ val)
  exact ⟨val,t,nx,run⟩

#print axioms lower_next
end Alias29.U2752.Signer.Scan.Attached.Route.Records
