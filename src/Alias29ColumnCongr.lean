import Alias29ColumnSeries
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
variable {h h' : Hash} {c c' : Ctx}

theorem fill_same {nl nr nl' nr' : St → OracleComp HashSpec (Option VT × St)}
    (left : ∀ s, evalWithAnswerFn h (nl s) = evalWithAnswerFn h' (nl' s))
    (right : ∀ s, evalWithAnswerFn h (nr s) = evalWithAnswerFn h' (nr' s))
    (b n : Nat) (u : Half) :
    evalWithAnswerFn h (fillM b nl nr n u) = evalWithAnswerFn h' (fillM b nl' nr' n u) := by
  induction n generalizing u with
  | zero => rw [fillM,fillM,evalWithAnswerFn_pure,evalWithAnswerFn_pure]
  | succ n ih =>
    rw [fillM,fillM]
    split
    · simp only [evalWithAnswerFn_pure]
    split
    · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,left]
      cases evalWithAnswerFn h' (nl' u.l) with
      | mk o s =>
        cases o <;> simp only [evalWithAnswerFn_pure,ih]
    · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,right]
      cases evalWithAnswerFn h' (nr' u.r) with
      | mk o s =>
        cases o <;> simp only [evalWithAnswerFn_pure,ih]

theorem next_same (t : Tr) (k i : Nat)
    (same : orcT h c t k i = orcT h' c' t k i) (s : St) :
    evalWithAnswerFn h (nextM c t k i s) = evalWithAnswerFn h' (nextM c' t k i s) := by
  induction t generalizing k i s with
  | tip r =>
    cases s with
    | join => simp [nextM,evalWithAnswerFn_pure]
    | tip seen =>
      rw [nextM,nextM]
      split
      next ok =>
        have e := congrFun (congrArg Prod.snd same) (⟨seen.length,ok⟩ : Fin r)
        simp only [orcT] at e
        simp only [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure,e]
        rfl
      · simp only [evalWithAnswerFn_pure]
  | join b n l r ihl ihr =>
    cases s with
    | tip => simp [nextM,evalWithAnswerFn_pure]
    | join seen a d xs ys q =>
      have ll : orcT h c l (k-1) (2*i) = orcT h' c' l (k-1) (2*i) :=
        congrArg (fun p => p.1.1) same
      have rr : orcT h c r (k-1) (2*i+1) = orcT h' c' r (k-1) (2*i+1) :=
        congrArg (fun p => p.1.2) same
      have e := fill_same (ihl _ _ ll) (ihr _ _ rr) b (l.cap+r.cap) ⟨a,d,xs,ys,q⟩
      rw [nextM,nextM]
      split
      · rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,e]
        cases evalWithAnswerFn h' (fillM b (nextM c' l (k-1) (2*i))
            (nextM c' r (k-1) (2*i+1)) (l.cap+r.cap) ⟨a,d,xs,ys,q⟩) with
        | mk ok t =>
          have valid (u v : Node) : h (c.ask k i 0 u v) = h' (c'.ask k i 0 u v) :=
            congrFun (congrArg Prod.snd same) (u,v)
          cases ok <;> cases g : t.q <;>
            simp only [g,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure,valid] <;> try rfl
      · simp only [evalWithAnswerFn_pure]
#print axioms next_same
end
end Alias29.Images.FieldTree.Sr.Signer
