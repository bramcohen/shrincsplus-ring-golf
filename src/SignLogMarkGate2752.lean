import SignLogKeyLost2752
import SignTopTokens
import Uniform2752MarkPartition

/-! Condition on the mark of the two original root nodes, before narrowing.
See SignLogMarkTail2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull word_scan)
open Uniform2752.GiveUp.Marks (lostMu eval_lostMu)
open Uniform2752.KeyTreeSep (QAll KeyWord qall_bind qall_pure qall_root_layer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def markOf (o : Option (Node × Node)) : Uniform2752.Digest.Mark :=
  Signer.TopTokens.mark (o.getD (0,0))

variable (sk : SecretKey) (μ : Uniform2752.Digest.Mark)

def markedLost := lostMu (KeygenTie.plan.lost sk) (root scanFull sk) markOf μ

theorem marked_words : QAll KeyWord (markedLost sk μ) :=
  qall_bind _ _ _ (KeygenTie.lost_words sk) fun _ =>
    qall_bind _ _ _ (qall_root_layer scanFull sk word_scan) fun _ => qall_pure _ _

theorem marked_pair (h : Hash) (ok : evalWithAnswerFn h (markedLost sk μ) = false) :
    ∃ p, evalWithAnswerFn h (root scanFull sk) = some p ∧ Signer.TopTokens.mark p = μ := by
  rw [markedLost, eval_lostMu, Keygen.Plan.lost, KeygenTie.model,
    evalWithAnswerFn_map, evalWithAnswerFn_map] at ok
  cases e : evalWithAnswerFn h (root scanFull sk) with
  | none => simp [e] at ok
  | some p =>
    refine ⟨p,rfl,?_⟩
    simpa [e,markOf] using ok

#print axioms marked_words
#print axioms marked_pair
end
end Alias29.U2752.SignerLog.Scan.TargetStages
