import Alias29ColumnModelScan
import Alias29SrRef5
namespace Alias29.Images.FieldTree.Sr.Inputs
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 290000
set_option maxRecDepth 3200
variable {h h' : Hash} {c c' : Ctx}

theorem fill_same {nl nr nl' nr' : PSt → OracleComp HashSpec (Bool × PSt)}
    (left : ∀ s, evalWithAnswerFn h (nl s) = evalWithAnswerFn h' (nl' s))
    (right : ∀ s, evalWithAnswerFn h (nr s) = evalWithAnswerFn h' (nr' s))
    (b n : Nat) (u : HalfP) :
    evalWithAnswerFn h (fillP b nl nr n u) = evalWithAnswerFn h' (fillP b nl' nr' n u) := by
  induction n generalizing u with
  | zero => simp only [fillP,evalWithAnswerFn_pure]
  | succ n ih =>
    rw [fillP,fillP]
    split
    · simp only [evalWithAnswerFn_pure]
    split
    · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,left]
      cases evalWithAnswerFn h' (nl' u.l) with
      | mk o s =>
        cases o <;> simp only [evalWithAnswerFn_pure,ih,ite_true,Bool.false_eq_true,ite_false]
    · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,right]
      cases evalWithAnswerFn h' (nr' u.r) with
      | mk o s =>
        cases o <;> simp only [evalWithAnswerFn_pure,ih,ite_true,Bool.false_eq_true,ite_false]
def PairEq (h h' : Hash) (c c' : Ctx) (k i : Nat) :=
  ∀ u v : Node, h (c.ask k i 0 u v) = h' (c'.ask k i 0 u v)
theorem ask_same {k i : Nat} (e : PairEq h h' c c' k i) (a b : PSt) (p : Nat × Nat) :
    evalWithAnswerFn h (askP c k i a b p) = evalWithAnswerFn h' (askP c' k i a b p) := by
  simp only [askP,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure,e _ _]
theorem next_same (t : Tr) (k i : Nat)
    (same : orcT h c t k i = orcT h' c' t k i) (s : PSt) :
    evalWithAnswerFn h (nextP c t k i s) = evalWithAnswerFn h' (nextP c' t k i s) := by
  induction t generalizing k i s with
  | tip r =>
    cases s with
    | join => simp [nextP,evalWithAnswerFn_pure]
    | tip es =>
      rw [nextP,nextP]
      split
      next ok =>
        have e := congrFun (congrArg Prod.snd same) (⟨es.length,ok⟩ : Fin r)
        simp only [orcT] at e
        simp only [tipP,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure,e]
      · simp only [evalWithAnswerFn_pure]
  | join b n l r ihl ihr =>
    cases s with
    | tip => simp [nextP,evalWithAnswerFn_pure]
    | join es a d z q =>
      have ll : orcT h c l (k-1) (2*i) = orcT h' c' l (k-1) (2*i) := congrArg (fun p => p.1.1) same
      have rr : orcT h c r (k-1) (2*i+1) = orcT h' c' r (k-1) (2*i+1) := congrArg (fun p => p.1.2) same
      have e := fill_same (ihl _ _ ll) (ihr _ _ rr) b (l.cap+r.cap) ⟨a,d,z,q⟩
      have valid : PairEq h h' c c' k i := fun u v => congrFun (congrArg Prod.snd same) (u,v)
      rw [nextP,nextP]
      split
      · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,e]
        cases evalWithAnswerFn h' (fillP b (nextP c' l (k-1) (2*i))
            (nextP c' r (k-1) (2*i+1)) (l.cap+r.cap) ⟨a,d,z,q⟩) with
        | mk ok t =>
          cases ok <;> cases g : t.q <;>
            simp only [g,evalWithAnswerFn_bind,evalWithAnswerFn_pure,ask_same valid] <;> try rfl
      · simp only [evalWithAnswerFn_pure]
#print axioms next_same
end
end Alias29.Images.FieldTree.Sr.Inputs
