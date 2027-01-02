import Uniform2752NonceBuilderWalk

/-! Actual lower group replies. See ReaderBuilderCoefficients2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Uniform2752.Reader.PM
open Uniform2752.Reader.PlaceLayers
open _root_.Alias29.Images.FieldTree (coefsOf coefsM joinAns seqM wirePrfHt nGrps grpCalls grpCoefs)
open _root_.Alias29.Images.Tree (seed128)
open _root_.Alias29.Contest (hQuery)
open _root_.Alias29.U2754.Images
open _root_.Alias29.U2752
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.LogHeap.Logical (leaves)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (groupedLeaf)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

theorem lowerReply {r : RawTable} {sk : SecretKey} {h H : Hash}
    {l t g j : ℕ} (co : CoeffAt sk r h) (hl : l < 4) (ht : t < treesL l)
    (hg : g < nGrps l) (hj : j < grpCalls l g) :
    h (wirePrfHt l t g j (seed128 sk)) = mixed r H (wirePrfHt l t g j (seed128 0)) := by
  have bound : t < _root_.Alias29.U2754.Images.trees ⟨l,hl⟩ := by
    rw [← UpperWalk.treeBound]
    exact ht
  let a : Address := ⟨⟨⟨l,hl⟩,⟨t,bound⟩,⟨g,hg⟩⟩,⟨j,hj⟩⟩
  have off : cls (request (seed128 0) a) = none :=
    cls_prfL false l t g j (seed128 0)
  change h (request (seed128 sk) a) = mixed r H (request (seed128 0) a)
  rw [co,mixed,UpperWalk.mix,off]
  exact (UpperWalk.rawAt r a).symm

theorem replySeq (x : Hash) (q : ℕ → Query) (n j : ℕ) :
    evalWithAnswerFn x (seqM (fun i => hQuery (q i)) n j) =
      List.ofFn (fun i : Fin n => x (q (j+i.val))) := by
  induction n generalizing j with
  | zero => rw [seqM,evalWithAnswerFn_pure]; simp
  | succ n ih =>
    rw [seqM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
      List.ofFn_succ,ih]
    refine congrArg₂ List.cons rfl (congrArg List.ofFn ?_)
    funext i
    rw [Fin.val_succ,show j+1+i.val = j+(i.val+1) by omega]

theorem physicalCoefficients {r : RawTable} {sk : SecretKey} {h H : Hash}
    {b : Layer} {t : Word} {f : ℕ} (co : CoeffAt sk r h)
    (ht : t.toNat < treesL (LowerLeaf.layer b)) (hf : f < leaves b) :
    coefsOf (LowerLeaf.digits b (f/12))
      (joinAns (LowerLeaf.replies h b (seed128 sk) t (f/12))) =
    refCo (mixed r H) (LowerLeaf.layer b) t.toNat f := by
  have hl : LowerLeaf.layer b < 4 := by cases b <;> decide
  have hg : f/12 < nGrps (LowerLeaf.layer b) := by
    have e : nGrps (LowerLeaf.layer b) = LowerLeaf.groups b := by cases b <;> rfl
    rw [e]
    exact (groupedLeaf hf).1
  have calls : grpCalls (LowerLeaf.layer b) (f/12) = LowerLeaf.calls b (f/12) := by
    cases b <;> rfl
  have digits : grpCoefs (LowerLeaf.layer b) (f/12) = LowerLeaf.digits b (f/12) := by
    cases b <;> rfl
  unfold refCo coefsM
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure,digits,calls]
  rw [replySeq _ (fun j => wirePrfHt (LowerLeaf.layer b) t.toNat (f/12) j (seed128 0))]
  unfold LowerLeaf.replies
  refine congrArg (coefsOf _) (congrArg joinAns (congrArg List.ofFn ?_))
  funext i
  rw [Nat.zero_add]
  exact lowerReply co hl ht hg (by rw [calls]; exact i.isLt)

#print axioms lowerReply
#print axioms replySeq
#print axioms physicalCoefficients
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
