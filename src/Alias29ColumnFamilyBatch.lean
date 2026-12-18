import Alias29ColumnFamilyNext
namespace Alias29.Images.FieldTree.Sr.Inputs
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 290000
set_option maxRecDepth 3200
variable {h h' : Hash} {c c' : Ctx}

theorem tips_same {r k i : Nat} 
    (same : orcT h c (.tip r) k i = orcT h' c' (.tip r) k i)
    (n : Nat) (es : List PEnt) (le : n+es.length ≤ r) :
    evalWithAnswerFn h (tipsP c k i n es) = evalWithAnswerFn h' (tipsP c' k i n es) := by
  induction n generalizing es with
  | zero => simp only [tipsP,evalWithAnswerFn_pure]
  | succ n ih =>
    have e := congrFun (congrArg Prod.snd same) (⟨es.length,by omega⟩ : Fin r)
    simp only [orcT] at e
    simp only [tipsP,tipP,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure,e]
    apply ih
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
theorem more_same {k i : Nat} (v : PairEq h h' c c' k i) (b n : Nat) (l r : PSt)
    (X Y : List PEnt) (fuel : Nat) (es : List PEnt) (s : Nat) (q : List (Nat × Nat)) :
    evalWithAnswerFn h (moreP c b n k i l r X Y fuel es s q) =
    evalWithAnswerFn h' (moreP c' b n k i l r X Y fuel es s q) := by
  induction fuel generalizing es s q with
  | zero => simp only [moreP,evalWithAnswerFn_pure]
  | succ n ih =>
    cases q <;> simp only [moreP] <;> split_ifs <;>
      simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,ask_same v,ih]
theorem use_same {k i : Nat} (v : PairEq h h' c c' k i) (l r : PSt)
    (F : List PEnt) (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat) :
    evalWithAnswerFn h (useP c k i l r F ps es out) =
    evalWithAnswerFn h' (useP c' k i l r F ps es out) := by
  induction ps generalizing es out with
  | nil => simp only [useP,evalWithAnswerFn_pure]
  | cons p ps ih =>
    rw [useP,useP]
    split <;> simp only [evalWithAnswerFn_bind,ask_same v,ih]
theorem batch_same (t : Tr) (k i : Nat)
    (same : orcT h c t k i = orcT h' c' t k i) (s : PSt) :
    evalWithAnswerFn h (batchP c t k i s) = evalWithAnswerFn h' (batchP c' t k i s) := by
  induction t generalizing k i s with
  | tip r =>
    cases s with
    | join => simp [batchP,evalWithAnswerFn_pure]
    | tip es =>
      by_cases le : es.length ≤ r
      · simp only [batchP,evalWithAnswerFn_bind,evalWithAnswerFn_pure,
          tips_same same (r-es.length) es (by omega)]
      · simp only [batchP,show r-es.length=0 by omega,tipsP,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  | join b n l r ihl ihr =>
    cases s with
    | tip => simp [batchP,evalWithAnswerFn_pure]
    | join es a d z q =>
      have ll : orcT h c l (k-1) (2*i) = orcT h' c' l (k-1) (2*i) := congrArg (fun p => p.1.1) same
      have rr : orcT h c r (k-1) (2*i+1) = orcT h' c' r (k-1) (2*i+1) := congrArg (fun p => p.1.2) same
      have v : PairEq h h' c c' k i := fun u w => congrFun (congrArg Prod.snd same) (u,w)
      simp only [batchP,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ihl _ _ ll,ihr _ _ rr,
        more_same v,use_same v]
#print axioms batch_same
end
end Alias29.Images.FieldTree.Sr.Inputs
