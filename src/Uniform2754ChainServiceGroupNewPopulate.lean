import Alias29PkExecution
import Uniform2754ChainServiceSaltMachineNewSearch
import Uniform2754ChainServiceSaltMachineNewFeed
import Alias29TreeField

namespace Uniform2753.Service.Crown
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2753.Leaf Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.Tree (htN)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 6200

/-- Read the coefficients once per batch, including the last partial batch. -/
def load (seed : BitVec 128) (cs : List ℕ) (lf : ℕ) : Effect (List ℕ) :=
  if lf % 12 = 0 then coefsM seed 3 0 (lf/12) else pure cs

abbrev Cache := ℕ → List Node

def populate (seed : BitVec 128) : ℕ → Effect (List ℕ × Cache)
  | 0 => pure ([],fun _ => [])
  | n+1 => do
    let b ← populate seed n
    let cs ← load seed b.1 n
    let e ← bundle 3 0 n cs
    return (cs,Function.update b.2 n e.1)

variable (h : Hash) (seed : BitVec 128)

theorem lastCoefs (n : ℕ) : (evalWithAnswerFn h (populate seed (n+1))).1 =
    evalWithAnswerFn h (coefsM seed 3 0 (n/12)) := by
  induction n with
  | zero => simp only [populate,load,Nat.zero_mod,if_true,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  | succ n ih =>
    rw [populate,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    dsimp only
    unfold load
    split
    · rfl
    · rw [evalWithAnswerFn_pure,ih,show (n+1)/12 = n/12 by omega]

theorem cachedAt (n lf : ℕ) (hl : lf < n) :
    (evalWithAnswerFn h (populate seed n)).2 lf = (evalWithAnswerFn h (preview 3 0 lf seed)).1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : lf = n
    · subst lf
      have same := lastCoefs h seed n
      rw [populate,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at same ⊢
      dsimp only at same ⊢
      rw [Function.update_self,same,preview,evalWithAnswerFn_bind]
      rfl
    · rw [populate,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
      exact (Function.update_of_ne e _ _).trans (ih (by omega))

theorem readCount (l tree g : ℕ) :
    calls h (coefsM seed l tree g) = grpCalls l g := by
  have count (n i : ℕ) : calls h (seqM (fun j => ShrincsGolfCandidate.S2795.Scheme.hQuery (wirePrfHt l tree g j seed)) n i) = n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have q (x : Query) : calls h (ShrincsGolfCandidate.S2795.Scheme.hQuery x) = 1 := rfl
      rw [seqM,calls_bind,q,calls_bind,ih,calls_pure]
      omega
  rw [coefsM,calls_bind,count,calls_pure,Nat.add_zero]

theorem populateCost (n : ℕ) (hn : n ≤ 412) :
    calls h (populate seed n) = n*923 + 13*((min n 408+11)/12) + (if 408 < n then 5 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := ih (by omega)
    have price : (∑ c ∈ Finset.range (profile 3).size, (profile 3).top c) = 923 := by
      decide
    rw [populate,calls_bind,calls_bind,calls_bind,calls_pure,bundled_calls,price,prev]
    unfold load
    by_cases loadNow : n % 12 = 0
    · rw [if_pos loadNow,readCount]
      unfold grpCalls grpLeaves
      rw [show htN 3 = 412 by rfl]
      split_ifs <;> omega
    · rw [if_neg loadNow,calls_pure]
      split_ifs <;> omega

theorem populate_total : calls h (populate seed 412) = 380723 :=
  populateCost h seed 412 le_rfl

#print axioms cachedAt
#print axioms populate_total
end
end Uniform2753.Service.Crown

namespace Uniform2753.Service.Crown
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2753.Leaf
open Alias29.Images
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000
set_option pp.maxSteps 400

def topPair (v : Result) : Pk.Top :=
  v.map (fun p => (p.1.extractLsb' 0 128,p.2.extractLsb' 0 128))

def tree (seed : BitVec 128) : Effect Pk.Top := do
  let b ← populate seed 412
  let v ← search b.2
  return topPair v

def keygen (sk : SecretKey) : Effect (Option PublicKey) :=
  some <$> Pk.kgPlan (tree (Tree.seed128 sk))

variable (h : Hash) (seed : BitVec 128)

theorem search_populated (f : Cache)
    (eq : ∀ lf < 412, f lf = (evalWithAnswerFn h (preview 3 0 lf seed)).1) :
    search (evalWithAnswerFn h (populate seed 412)).2 = search f :=
  search_eq _ _ (fun lf low => (cachedAt h seed 412 lf low).trans (eq lf low).symm)

theorem tree_exact (f : Cache)
    (eq : ∀ lf < 412, f lf = (evalWithAnswerFn h (preview 3 0 lf seed)).1) :
    evalWithAnswerFn h (tree seed) = topPair (evalWithAnswerFn h (search f)) ∧
    calls h (tree seed) = 380723 + calls h (search f) := by
  have same := search_populated h seed f eq
  constructor
  · rw [tree,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,same]
  · rw [tree,calls_bind,calls_bind,calls_pure,Nat.add_zero,same,populate_total]

theorem pk_calls (p : BitVec 128 × BitVec 128) : calls h (Pk.root p) = 3 := by
  have q (x : Query) : calls h (ShrincsGolfCandidate.S2795.Scheme.hQuery x) = 1 := rfl
  rw [Pk.root,calls_bind,q,Pk.repeats,calls_bind,q,calls_bind,q,calls_pure]

theorem keygen_exact (sk : SecretKey) (f : Cache)
    (eq : ∀ lf < 412, f lf = (evalWithAnswerFn h (preview 3 0 lf (Tree.seed128 sk))).1) :
    evalWithAnswerFn h (keygen sk) =
      some (evalWithAnswerFn h (Pk.root ((topPair (evalWithAnswerFn h (search f))).getD (0,0)))) ∧
    calls h (keygen sk) = 380726 + calls h (search f) := by
  obtain ⟨ev,n⟩ := tree_exact h _ f eq
  constructor
  · rw [keygen,evalWithAnswerFn_map,Pk.kgPlan,evalWithAnswerFn_bind,ev]
  · rw [keygen,calls_map,Pk.kgPlan,calls_bind,pk_calls,n]
    omega

#print axioms keygen_exact
end
end Uniform2753.Service.Crown
