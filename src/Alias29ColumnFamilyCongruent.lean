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
section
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

section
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
