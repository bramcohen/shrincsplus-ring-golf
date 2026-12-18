import Alias29ColumnFamilyBatch
namespace Alias29.Images.FieldTree.Sr.Inputs
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 290000
set_option maxRecDepth 3200
variable {h h' : Hash} {c c' : Ctx}

variable {l r : Tr} {k : Nat}
theorem off_same (A : Judge) (v : PairEq h h' c c' k 0) (a d : PSt) (ps : List (Nat × Nat)) (n j : Nat) :
    evalWithAnswerFn h (offP c A k a d ps n j) = evalWithAnswerFn h' (offP c' A k a d ps n j) := by
  induction ps generalizing n j with
  | nil => simp only [offP,evalWithAnswerFn_pure]
  | cons p ps ih =>
    rw [offP,offP,evalWithAnswerFn_bind,evalWithAnswerFn_bind,
      evalWithAnswerFn_hQuery,evalWithAnswerFn_hQuery,v _ _]
    split
    · rfl
    split
    · rfl
    exact ih _ _
theorem rest_same (A : Judge) (b : Nat) (v : PairEq h h' c c' k 0)
    (ll : orcT h c l (k-1) 0 = orcT h' c' l (k-1) 0)
    (rr : orcT h c r (k-1) 1 = orcT h' c' r (k-1) 1)
    (n j : Nat) (s : HalfP) :
    evalWithAnswerFn h (restUP c A b l r k n j s) = evalWithAnswerFn h' (restUP c' A b l r k n j s) := by
  unfold restUP
  split
  · simp only [evalWithAnswerFn_pure]
  simp only [evalWithAnswerFn_bind,batch_same _ _ _ ll,batch_same _ _ _ rr,off_same A v]
  split <;> simp only [evalWithAnswerFn_pure]
theorem try_same (A : Judge) (b : Nat) (v : PairEq h h' c c' k 0)
    (ll : orcT h c l (k-1) 0 = orcT h' c' l (k-1) 0)
    (rr : orcT h c r (k-1) 1 = orcT h' c' r (k-1) 1)
    (f n j : Nat) (s : HalfP) :
    evalWithAnswerFn h (tryP c A b l r k f n j s) = evalWithAnswerFn h' (tryP c' A b l r k f n j s) := by
  induction f generalizing n j s with
  | zero => simp only [tryP,evalWithAnswerFn_pure]
  | succ f ih =>
    have e := fill_same (next_same _ _ _ ll) (next_same _ _ _ rr) b (l.cap+r.cap) s
    simp only [tryP,evalWithAnswerFn_bind,e]
    split
    · simp only [evalWithAnswerFn_bind,off_same A v]
      split <;> simp only [evalWithAnswerFn_pure,ih]
    · exact rest_same A b v ll rr _ _ _
theorem full_same (A : Judge) (t : Tr)
    (same : orcT h c t k 0 = orcT h' c' t k 0) :
    evalWithAnswerFn h (fullUP c A t k) = evalWithAnswerFn h' (fullUP c' A t k) := by
  cases t with
  | tip => simp only [fullUP,evalWithAnswerFn_pure]
  | join b n l r =>
    apply try_same
    · exact fun u w => congrFun (congrArg Prod.snd same) (u,w)
    · exact congrArg (fun p => p.1.1) same
    · exact congrArg (fun p => p.1.2) same
#print axioms full_same
end
end Alias29.Images.FieldTree.Sr.Inputs
