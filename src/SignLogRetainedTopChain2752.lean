import SignLogRetainedBankFrom2752

/-! See SignLogRetainedTopChain2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TopChain
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf OracleComp
open Alias29.Images.FieldTree (Node chainNodeOf startOf)
open PairWrite (Ends)
open Verifier.Reference.Selected (Agree)
variable {h : Hash} {f c j k n st : ℕ} {es : List Node} {X : Node} {Y : PairWrite.Ends}

def table (es : List Node) : PairWrite.Ends := fun j => es.getD j 0

def ends (lf : Top.Leaf) : PairWrite.Ends := table (Top.endpoints lf)

def step (h : Hash) (f c : ℕ) (es : List Node) (st : ℕ) (X : Node) :=
  chainNodeOf (h (Top.stepQuery f c st es X))

def marks (h : Hash) (f c : ℕ) (es : List Node) (st n : ℕ) (X : Node) :=
  evalWithAnswerFn h (Top.chain f c es st n X)

theorem more (h : Hash) (f c : ℕ) (es : List Node) (st n : ℕ) (X : Node) :
    marks h f c es st (n+1) X =
      X :: marks h f c es (st+1) n (step h f c es st X) := by
  unfold marks step
  rw [Top.chain,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  all_goals rfl

theorem starts (h : Hash) (f c : ℕ) (es : List Node) (st n : ℕ) (X : Node) :
    ∃ xs, marks h f c es st n X = X :: xs := by
  cases n with
  | zero => exact ⟨[],rfl⟩
  | succ n => exact ⟨_,more h f c es st n X⟩

theorem suffix (h : Hash) (f c : ℕ) (es : List Node) (st : ℕ) (X : Node) (hk : k ≤ n) :
    SuffixRun (step h f c es) (st+k) (n-k) ((marks h f c es st n X).getD k 0)
      ((marks h f c es st n X).getLastD 0) := by
  induction n generalizing k st X with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact Eq.refl X
  | succ n ih =>
    let Z := step h f c es st X
    let T := marks h f c es (st+1) n Z
    have last : (X::T).getLastD 0 = T.getLastD 0 := by
      obtain ⟨xs,e⟩ := starts h f c es (st+1) n Z
      unfold T
      rw [e]
      all_goals rfl
    rw [more]
    change SuffixRun _ _ _ ((X::T).getD k 0) ((X::T).getLastD 0)
    rw [last]
    cases k with
    | zero =>
      have tail := ih (k := 0) (st+1) Z (Nat.zero_le _)
      have first : T.getD 0 0 = Z := by
        obtain ⟨xs,e⟩ := starts h f c es (st+1) n Z
        unfold T
        rw [e,List.getD_cons_zero]
      change SuffixRun (step h f c es) (st+1) n (T.getD 0 0) (T.getLastD 0) at tail
      rw [first] at tail
      exact tail
    | succ i =>
      rw [List.getD_cons_succ,show st+(i+1) = st+1+i by omega,Nat.succ_sub_succ_eq_sub]
      exact ih (k := i) (st+1) Z (by omega)

theorem lastAt (lf : Top.Leaf) (j : ℕ) :
    (lf.getD j []).getLastD 0 = ends lf j := by
  induction lf generalizing j with
  | nil => cases j <;> rfl
  | cons m lf ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem appendAt (es : List Node) (X : Node) :
    table (es ++ [X]) es.length = X := by
  induction es with
  | nil => rfl
  | cons x es ih => exact ih

theorem appendBelow (es : List Node) (X : Node) (lt : j < es.length) :
    table (es ++ [X]) j = table es j := by
  induction es generalizing j with
  | nil => simp at lt
  | cons x es ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (j := j) (by simp only [List.length_cons] at lt; omega)

def block (h : Hash) (f : ℕ) (co : List ℕ) (n c : ℕ) (es : List Node) :=
  evalWithAnswerFn h (Top.chains f co n c es)

theorem blockMore (h : Hash) (f : ℕ) (co : List ℕ) (n c : ℕ) (es : List Node) :
    let m := marks h f c es 0 (Top.width c - 1) (startOf co f c)
    block h f co (n+1) c es = m :: block h f co n (c+1) (es ++ [m.getLastD 0]) := by
  intro m
  unfold block
  rw [Top.chains,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  all_goals rfl

theorem column (h : Hash) (f : ℕ) (co : List ℕ) (len : es.length = c)
    (early : Agree c (table es) Y)
    (later : ∀ i < n, ((block h f co n c es).getD i []).getLastD 0 = Y (c+i))
    (hj : j < n) :
    ∃ p, Agree (c+j) (table p) Y ∧
      (block h f co n c es).getD j [] =
        marks h f (c+j) p 0 (Top.width (c+j) - 1) (startOf co f (c+j)) := by
  induction n generalizing c es j with
  | zero => omega
  | succ n ih =>
    rw [blockMore] at later ⊢
    cases j with
    | zero => exact ⟨es,early,rfl⟩
    | succ j =>
      let m := marks h f c es 0 (Top.width c - 1) (startOf co f c)
      have moreLen : (es ++ [m.getLastD 0]).length = c+1 := by simp [len]
      have next : Agree (c+1) (table (es ++ [m.getLastD 0])) Y := by
        intro i hi
        by_cases eq : i = c
        · subst i
          have put := appendAt es (m.getLastD 0)
          rw [len] at put
          exact put.trans (later 0 (by omega))
        · exact (appendBelow es _ (by omega)).trans (early i (by omega))
      rw [List.getD_cons_succ,show c+(j+1) = c+1+j by omega]
      refine ih (j := j) moreLen next ?_ (by omega)
      intro i hi
      rw [show c+1+i = c+(i+1) by omega]
      exact later (i+1) (by omega)

theorem run (h : Hash) (f : ℕ) (co : List ℕ) (hj : j < 22) (hk : k < Top.width j) :
    let lf := evalWithAnswerFn h (Top.leafMarks f co)
    ∃ es, Agree j (table es) (ends lf) ∧
      SuffixRun (step h f j es) k (Top.width j - 1 - k)
        ((lf.getD j []).getD k 0) (ends lf j) := by
  intro lf
  have later : ∀ i < 22, (lf.getD i []).getLastD 0 = ends lf (0+i) := by
    intro i _
    rw [Nat.zero_add]
    exact lastAt lf i
  obtain ⟨p,prior,e⟩ := column h f co (es := []) (c := 0) (Y := ends lf) rfl
    (fun i hi => by omega) later hj
  rw [Nat.zero_add] at prior e
  change lf.getD j [] = _ at e
  have out := suffix h f j p 0 (startOf co f j) (show k ≤ Top.width j - 1 by omega)
  rw [Nat.zero_add,← e,lastAt] at out
  exact ⟨p,prior,out⟩

#print axioms more
#print axioms starts
#print axioms suffix
#print axioms lastAt
#print axioms appendAt
#print axioms appendBelow
#print axioms blockMore
#print axioms column
#print axioms run
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.TopChain
end
