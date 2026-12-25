import Uniform2753Counts
import Alias29TreeLeafRun
import Alias29ColumnContest

namespace Alias29.U2753.Leaf
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.Images.FieldTree
open Uniform2753.Fold
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 4200
noncomputable section

abbrev Effect (α : Type) := OracleComp HashSpec α
abbrev profile (l : Fin 4) := Row.chosen l

/-- The last plain endpoint is padded on the right when the plain count is odd.
    The following two pairs belong to tier 1 and the last one to tier 2. -/
def pair (r : Row) (es : List Node) (p : Nat) : Node × Node :=
  if p < r.m then pairOf (es.take r.plain) p
  else pairOf (es.drop r.plain) (p-r.m)

def message (r : Row) (tree lf c : Nat) (es : List Node) (k : Nat) (v : Node) : Query :=
  if c < r.plain then wireF r.layer tree lf c k v
  else wireFold r.layer tree lf c k v (pair r es (r.schedule c (r.top c - 1 - k)))

def chain (q : Nat → Node → Query) : Nat → Nat → Node → Effect Node
  | _, 0, v => pure v
  | k, n+1, v => do
    let a ← Alias29.Contest.hQuery (q k v)
    chain q (k+1) n (chainNodeOf a)

/-- All intermediate values, including the seed and the final endpoint.
The public opening depth may be determined after the leaf is used. -/
def store (q : Nat → Node → Query) : Nat → Nat → Node → Effect (Node × List Node)
  | _, 0, v => pure (v,[v])
  | k, n+1, v => do
    let a ← Alias29.Contest.hQuery (q k v)
    let e ← store q (k+1) n (chainNodeOf a)
    return (e.1, v :: e.2)

variable (h : Hash) (q : Nat → Node → Query)
theorem chain_calls (k n : Nat) (v : Node) : calls h (chain q k n v) = n := by
  induction n generalizing k v with
  | zero => rfl
  | succ n ih => rw [chain,calls_bind,calls_hQuery,ih,Nat.add_comm]

theorem store_calls (k n : Nat) (v : Node) : calls h (store q k n v) = n := by
  induction n generalizing k v with
  | zero => rfl
  | succ n ih =>
    rw [store,calls_bind,calls_hQuery,calls_bind,ih,calls_pure,Nat.add_zero,Nat.add_comm]

theorem resume (k n : Nat) (v : Node) (t : Nat) (ht : t ≤ n) :
    let e := evalWithAnswerFn h (store q k n v)
    e.2.length = n+1 ∧
    e.2.getD t 0 = evalWithAnswerFn h (chain q k t v) ∧
    e.1 = evalWithAnswerFn h (chain q (k+t) (n-t) (e.2.getD t 0)) := by
  induction n generalizing k v t with
  | zero =>
    obtain rfl : t = 0 := by omega
    exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    let a := chainNodeOf (evalWithAnswerFn h (Alias29.Contest.hQuery (q k v)))
    let y := evalWithAnswerFn h (store q (k+1) n a)
    have rec0 := ih (k+1) a 0 (Nat.zero_le _)
    change y.2.length = n+1 ∧ y.2.getD 0 0 = a ∧
      y.1 = evalWithAnswerFn h (chain q (k+1) n (y.2.getD 0 0)) at rec0
    have e : evalWithAnswerFn h (store q k (n+1) v) = (y.1,v::y.2) := by
      rw [store,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rw [e]
    refine ⟨congrArg Nat.succ rec0.1,?_,?_⟩
    · cases t with
      | zero => rfl
      | succ t =>
        rw [chain,evalWithAnswerFn_bind]
        exact (ih (k+1) a t (by omega)).2.1
    · cases t with
      | zero =>
        change y.1 = evalWithAnswerFn h (chain q k (n+1) v)
        rw [chain,evalWithAnswerFn_bind]
        exact rec0.2.2.trans (congrArg (fun x => evalWithAnswerFn h (chain q (k+1) n x)) rec0.2.1)
      | succ t =>
        rw [show k+(t+1) = k+1+t by omega,Nat.succ_sub_succ_eq_sub]
        exact (ih (k+1) a t (by omega)).2.2

def dbl (l : Fin 4) : Bool := (l.val == 1 || l.val == 2)
def low (l : Fin 4) := if dbl l then 119 else 120
def project (l : Fin 4) (v : BitVec 256) : Node :=
  if dbl l then leafNodeOf l v else merkleNodeOf v

def first (l : Fin 4) (tree lf nonce : Nat) (triple : List Node) :=
  wireCircuit 1 (by decide) KIND_WOTS_LEAF l tree lf 0 nonce triple
def second (l : Fin 4) (tree lf nonce : Nat) (a : BitVec 256) :=
  wireRep KIND_WOTS_LEAF l tree lf 0 nonce a

def tip (l : Fin 4) (tree lf nonce : Nat) (triple : List Node) : Effect Node := do
  let a ← Alias29.Contest.hQuery (first l tree lf nonce triple)
  if dbl l then
    let b ← Alias29.Contest.hQuery (second l tree lf nonce a)
    return project l b
  else return project l a

theorem tip_calls (l : Fin 4) (tree lf nonce : Nat) (triple : List Node) :
    calls h (tip l tree lf nonce triple) = if dbl l then 2 else 1 := by
  rw [tip,calls_bind,calls_hQuery]
  split <;> rfl

theorem project_value (l : Fin 4) (v : BitVec 256) :
    (project l v).toNat = v.toNat % 2^low l + (v.toNat / 2^128 % 2^64 % 131)*2^low l := by
  unfold project low
  cases dbl l <;> simp only [Bool.false_eq_true,if_true,if_false,leafNodeOf_toNat,leafLo,DBL,
    cond_true,merkleNodeOf,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,HI_A] <;> omega

#print axioms resume
#print axioms tip_calls
#print axioms project_value
end
end Alias29.U2753.Leaf

