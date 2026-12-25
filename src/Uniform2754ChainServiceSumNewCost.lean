import Uniform2754ChainServiceSumNewSchedule
import Uniform2754ChainServiceGroupNewLeaf

namespace Alias29.U2753.Leaf
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.Images.FieldTree Uniform2753.Fold Uniform2753.Bridge Finset
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 5000

variable (r : Row) (tree lf : ℕ)
abbrev Chains := List (List Node)

/-- Private chains are computed once. Each new column sees all the preceding endpoints. -/
def recordTo (seed : ℕ → Node) : ℕ → Effect (List Node × Chains)
  | 0 => pure ([],[])
  | n+1 => do
    let e ← recordTo seed n
    let a ← store (message r tree lf n e.1) 0 (r.top n) (seed n)
    return (e.1 ++ [a.1],e.2 ++ [a.2])

def marksAt (d : Digits) (cache : Chains) (c : ℕ) : Node :=
  (cache.getD c []).getD (r.start d c) 0

def verifyTo (d : Digits) (marks : ℕ → Node) : ℕ → Effect (List Node)
  | 0 => pure []
  | n+1 => do
    let es ← verifyTo d marks n
    let x ← chain (message r tree lf n es) (r.start d n) (d n) (marks n)
    return es ++ [x]

variable (h : Hash) (seed : ℕ → Node) (d : Digits) (marks : ℕ → Node)
theorem recordTo_calls (n : ℕ) :
    calls h (recordTo r tree lf seed n) = ∑ c ∈ range n, r.top c := by
  induction n with
  | zero => simp [recordTo,calls_pure]
  | succ n ih => rw [recordTo,calls_bind,calls_bind,ih,store_calls,calls_pure,Nat.add_zero,sum_range_succ]

theorem verifyTo_calls (n : ℕ) :
    calls h (verifyTo r tree lf d marks n) = ∑ c ∈ range n, d c := by
  induction n with
  | zero => simp [verifyTo,calls_pure]
  | succ n ih => rw [verifyTo,calls_bind,calls_bind,ih,chain_calls,calls_pure,Nat.add_zero,sum_range_succ]

theorem record_length (n : ℕ) :
    (evalWithAnswerFn h (recordTo r tree lf seed n)).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [recordTo,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    simp only [List.length_append,List.length_cons,List.length_nil,ih]

theorem restored (v : r.Valid d) (n : ℕ) (hn : n ≤ r.size)
    (read : ∀ c < n, marks c = marksAt r d (evalWithAnswerFn h (recordTo r tree lf seed n)).2 c) :
    evalWithAnswerFn h (verifyTo r tree lf d marks n) =
      (evalWithAnswerFn h (recordTo r tree lf seed n)).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let e := evalWithAnswerFn h (recordTo r tree lf seed n)
    let q := message r tree lf n e.1
    let a := evalWithAnswerFn h (store q 0 (r.top n) (seed n))
    have len : e.2.length = n := record_length .. 
    have eq : evalWithAnswerFn h (recordTo r tree lf seed (n+1)) =
        (e.1 ++ [a.1],e.2 ++ [a.2]) := by
      rw [recordTo,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rw [eq] at read ⊢
    have prev : evalWithAnswerFn h (verifyTo r tree lf d marks n) = e.1 := by
      apply ih (by omega)
      intro c hc
      refine (read c (by omega)).trans ?_
      change marksAt r d (e.2 ++ [a.2]) c = marksAt r d e.2 c
      simp only [marksAt,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : c < e.2.length)]
    have last : marks n = a.2.getD (r.start d n) 0 := by
      refine (read n (by omega)).trans ?_
      change marksAt r d (e.2 ++ [a.2]) n = _
      simp only [marksAt,List.getD_eq_getElem?_getD,List.getElem?_append_right len.le,len,Nat.sub_self]
      <;> rfl
    have step := Row.start_steps v (show n < r.size by omega)
    have E : a.1 = evalWithAnswerFn h (chain q (0+r.start d n) (r.top n-r.start d n)
        (a.2.getD (r.start d n) 0)) :=
      (resume h q 0 (r.top n) (seed n) (r.start d n) (by omega)).2.2
    rw [Nat.zero_add, show r.top n-r.start d n = d n by omega, ←last] at E
    rw [verifyTo,evalWithAnswerFn_bind,prev,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    exact congrArg (fun x => e.1 ++ [x]) E.symm

variable (l : Fin 4)
def verifyTip (l : Fin 4) (tree lf nonce : ℕ) (d : Digits) (marks : ℕ → Node) : Effect Node := do
  let es ← verifyTo (profile l) tree lf d marks (profile l).size
  tip l tree lf nonce (es.drop ((profile l).plain+6))

def recordTip (l : Fin 4) (tree lf nonce : ℕ) (seed : ℕ → Node) : Effect (Node × Chains) := do
  let e ← recordTo (profile l) tree lf seed (profile l).size
  let z ← tip l tree lf nonce (e.1.drop ((profile l).plain+6))
  return (z,e.2)

def tipCharge (i : Fin 4) := if dbl i then 2 else 1
def verifyCharge (i : Fin 4) := newV i + tipCharge i
def buildCharge (i : Fin 4) := (∑ c ∈ range (profile i).size, (profile i).top c) + tipCharge i

theorem verifyTip_calls (nonce : ℕ) (v : (profile l).Valid d) :
    calls h (verifyTip l tree lf nonce d marks) = verifyCharge l := by
  rw [verifyTip,calls_bind,verifyTo_calls,tip_calls,v.2]
  rfl

theorem recordTip_calls (nonce : ℕ) :
    calls h (recordTip l tree lf nonce seed) = buildCharge l := by
  rw [recordTip,calls_bind,calls_bind,recordTo_calls,tip_calls,calls_pure,Nat.add_zero]
  rfl

theorem verifyTip_record (nonce : ℕ) (v : (profile l).Valid d) :
    let out := evalWithAnswerFn h (recordTip l tree lf nonce seed)
    evalWithAnswerFn h (verifyTip l tree lf nonce d (marksAt (profile l) d out.2)) = out.1 := by
  simp only [recordTip,verifyTip,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rw [restored (profile l) tree lf h seed d _ v _ le_rfl (fun _ _ => rfl)]

theorem charges :
    (∀ i : Fin 4, verifyCharge i = [437,398,436,398].getD i 0 ∧
      buildCharge i = [1114,926,1115,924].getD i 0) ∧
    589 + (verifyCharge 0 + verifyCharge 1 + verifyCharge 2 + verifyCharge 3) = 2258 := by
  decide +kernel

#print axioms verifyTip_record
#print axioms charges
end
end Alias29.U2753.Leaf
