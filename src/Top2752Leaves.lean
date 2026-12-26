import Alias29TreeFold
import Alias29TreeLeafSim
import Alias29TreeField
import VerificationFoldPairs
import Alias29ColumnContest

/-!
# The 412 HT3 leaves of the 2,752 signer, with every chain mark retained

Statement.

* `leaves sk : OracleComp HashSpec (List Leaf)` computes, for leaves 0 to 411 in order, the 22
  WOTS chains of HT3 and keeps every mark: `Leaf = List (List Node)`, chain `c` being the
  list of its `width c` values (step zero is the chain start, the last entry is the endpoint;
  `width 0 = 42`, otherwise 43). Before leaf `i` with `i % 12 = 0` it requests the coefficients
  of group `i / 12` (`coefsM (seed128 sk) 3 0`, `min 12 (412 - 12 g) + 1` calls). Chain `c`
  starts at `startOf co i c` (the group polynomial at `22 (i % 12) + c + 1`, mod `P_F`). Step
  `st` of chain `c` hashes `wireF 3 0 i c st x` for `c < 13`, and for `c ≥ 13` the folded
  `wireFold 3 0 i c st x (foldPair ends (c - 13) (41 - st))` of the endpoints of the earlier
  chains; the answer is reduced by `chainNodeOf` (121 low bits and a digit below 131).
* `visits_eq`: the fold schedule `visits` is the census schedule `(layer 3).schedule` used by
  the verifier, and `width_eq`: `width c = (layer 3).widths c` for every chain.
* `leaves_calls : calls h (leaves sk) = 380723` for every hash `h`
  (447 coefficient requests and 412 · (41 + 21 · 42) chain steps).
* `leaves_shape`: under every hash the result has 412 leaves, each with 22 chains, chain `c`
  having `width c` marks, and every mark below `131 * 2^121`.
* `triple m` is the leaf's terminal triple (the endpoints of chains 19, 20, 21), which the
  leaf calls hash.

What is tied to the image: the query constructors, the coefficient requests, the reduction and
the order of calls are those of `tools/check_keygen_image_2752.py` (`endpoints`) and of
docs/HypertreeImage2752.md, read by hand. No machine simulation of the HT3 routine is proved
here; the theorems are about these Lean functions only.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Contest (calls hQuery calls_bind calls_pure calls_hQuery)
open Alias29.Images.FieldTree (Node wireF wireFold chainNodeOf coefsM startOf seqM grpCalls)
open Alias29.Images.Tree (seed128)
set_option autoImplicit false

/-- Marks of chain `c` of an HT3 leaf. -/
def width (c : Nat) : Nat := if c = 0 then 42 else 43

/-- The pair visited by absorbing chain `i` at depth `j` from the top (7 pairs). -/
def visits (i j : Nat) : Nat :=
  let t := if i < 4 then 0 else if i < 6 then 2 else 3
  if j < t then (if t = 3 ∧ j = 0 then 9 else 7 + (j - (t - 2) + (if i = 5 ∨ i = 7 then 1 else 0)) % 2)
  else ([0, 2, 4, 5, 1, 3, 0, 3, 6].getD i 0 + (j - t)) % 7

/-- The two earlier endpoints that a step of absorbing chain `i` at depth `j` reads. -/
def foldPair (ends : List Node) (i j : Nat) : Node × Node :=
  let p := visits i j
  let first := if p < 7 then 2 * p else 13 + 2 * (p - 7)
  (ends.getD first 0, if p = 6 then 0 else ends.getD (first + 1) 0)

/-- The query of step `st` of chain `c` of leaf `lf`. -/
def stepQuery (lf c st : Nat) (ends : List Node) (x : Node) : Query :=
  if c < 13 then wireF 3 0 lf c st x else wireFold 3 0 lf c st x (foldPair ends (c - 13) (41 - st))

/-- All values of one chain, from the start through `n` steps. -/
def chain (lf c : Nat) (ends : List Node) : Nat → Nat → Node → OracleComp HashSpec (List Node)
  | _, 0, x => pure [x]
  | st, n + 1, x => do
    let a ← hQuery (stepQuery lf c st ends x)
    let rest ← chain lf c ends (st + 1) n (chainNodeOf a)
    pure (x :: rest)

/-- Chains `c, c+1, …` (`k` of them) of leaf `lf`, given the endpoints so far. -/
def chains (lf : Nat) (co : List Nat) : Nat → Nat → List Node → OracleComp HashSpec (List (List Node))
  | 0, _, _ => pure []
  | k + 1, c, ends => do
    let m ← chain lf c ends 0 (width c - 1) (startOf co lf c)
    let ms ← chains lf co k (c + 1) (ends ++ [m.getLastD 0])
    pure (m :: ms)

abbrev Leaf := List (List Node)

/-- The 22 chains of leaf `lf` with coefficient list `co`. -/
def leafMarks (lf : Nat) (co : List Nat) : OracleComp HashSpec Leaf := chains lf co 22 0 []

/-- The coefficients for leaf `i`: requested at a group start, otherwise kept. -/
def refresh (sk : SecretKey) (i : Nat) (co : List Nat) : OracleComp HashSpec (List Nat) :=
  if i % 12 = 0 then coefsM (seed128 sk) 3 0 (i / 12) else pure co

/-- Leaves `i, i+1, …` (`k` of them), refreshing the coefficients at each group start. -/
def walk (sk : SecretKey) : Nat → Nat → List Nat → OracleComp HashSpec (List Leaf)
  | 0, _, _ => pure []
  | k + 1, i, co => do
    let co' ← refresh sk i co
    let m ← leafMarks i co'
    let ms ← walk sk k (i + 1) co'
    pure (m :: ms)

/-- The 412 HT3 leaves with all marks. -/
def leaves (sk : SecretKey) : OracleComp HashSpec (List Leaf) := walk sk 412 0 []

def endpoints (m : Leaf) : List Node := m.map (·.getLastD 0)
/-- The terminal triple: endpoints of chains 19, 20 and 21. -/
def triple (m : Leaf) : Node × Node × Node :=
  ((endpoints m).getD 19 0, (endpoints m).getD 20 0, (endpoints m).getD 21 0)

/-! ### Agreement with the census row -/

theorem visits_eq : ∀ i : Fin 9, ∀ j : Fin 42,
    visits i.val j.val = (Uniform2752.CountScreen.layer 3).schedule i j.val := by
  decide +kernel

theorem width_eq : ∀ c : Fin ((Uniform2752.CountScreen.layer 3).plain + 9),
    width c.val = (Uniform2752.CountScreen.layer 3).widths c := by
  decide +kernel

/-! ### Call counts -/

theorem calls_chain (h : Hash) (lf c : Nat) (ends : List Node) :
    ∀ (n st : Nat) (x : Node), calls h (chain lf c ends st n x) = n
  | 0, _, _ => rfl
  | n + 1, st, x => by
    simp only [chain, calls_bind, calls_hQuery, calls_pure, calls_chain h lf c ends n]
    omega

theorem calls_chains (h : Hash) (lf : Nat) (co : List Nat) :
    ∀ (k c : Nat) (ends : List Node), 1 ≤ c → calls h (chains lf co k c ends) = 42 * k
  | 0, _, _, _ => rfl
  | k + 1, c, ends, hc => by
    have w : width c - 1 = 42 := by simp [width]; omega
    simp only [chains, calls_bind, calls_pure, calls_chain, w,
      calls_chains h lf co k (c + 1) _ (by omega)]
    omega

theorem calls_leaf (h : Hash) (lf : Nat) (co : List Nat) : calls h (leafMarks lf co) = 923 := by
  unfold leafMarks
  rw [chains, calls_bind, calls_chain, calls_bind, calls_chains h lf co 21 1 _ le_rfl, calls_pure]
  rfl

theorem calls_seqM {α : Type} (h : Hash) (f : Nat → OracleComp HashSpec α)
    (one : ∀ c, calls h (f c) = 1) :
    ∀ (n i : Nat), calls h (seqM f n i) = n
  | 0, _ => rfl
  | n + 1, i => by
    simp only [seqM, calls_bind, one, calls_pure, calls_seqM h f one n]
    omega

theorem calls_coefs (h : Hash) (seed : BitVec 128) (g : Nat) :
    calls h (coefsM seed 3 0 g) = grpCalls 3 g := by
  simp only [coefsM, calls_bind, calls_pure]
  rw [calls_seqM h _ (fun _ => rfl)]
  rfl

/-- Coefficient requests made before leaf `i`. -/
def coefCalls (i : Nat) : Nat := if i % 12 = 0 then grpCalls 3 (i / 12) else 0

theorem calls_walk (h : Hash) (sk : SecretKey) :
    ∀ (k i : Nat) (co : List Nat),
      calls h (walk sk k i co) = ((List.range k).map fun j => coefCalls (i + j) + 923).sum
  | 0, _, _ => rfl
  | k + 1, i, co => by
    have e : calls h (refresh sk i co) = coefCalls i := by
      unfold coefCalls refresh
      split
      · exact calls_coefs h _ _
      · rfl
    simp only [walk, calls_bind, calls_pure, calls_leaf, e, calls_walk h sk k (i + 1)]
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def, Nat.succ_eq_add_one]
    have s : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp only [s]
    omega

theorem leaves_calls (h : Hash) (sk : SecretKey) : calls h (leaves sk) = 380723 := by
  rw [leaves, calls_walk]
  decide +kernel

/-! ### Shape of the result -/

theorem chainNodeOf_lt (a : BitVec 256) : (chainNodeOf a).toNat < 131 * 2^121 := by
  have lo := (a.extractLsb' 0 121).isLt
  have hi := Nat.mod_lt (a.extractLsb' 128 64).toNat (show 0 < 131 by decide)
  have v : (a.extractLsb' 0 121).toNat + (a.extractLsb' 128 64).toNat % 131 * 2^121 <
      131 * 2^121 := by
    have : (a.extractLsb' 128 64).toNat % 131 * 2^121 ≤ 130 * 2^121 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  unfold chainNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans v (by decide))]
  exact v

theorem startOf_lt (co : List Nat) (lf c : Nat) : (startOf co lf c).toNat < 131 * 2^121 := by
  have p := Alias29.Images.FieldTree.polyAt_lt (Alias29.Images.FieldTree.L_MAX * (lf % 12) + c + 1) co
  have pf : Alias29.Images.FieldTree.P_F < 131 * 2^121 := by decide
  unfold startOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (lt_trans p pf) (by decide))]
  exact lt_trans p pf

/-- Every value is below `131 * 2^121`. -/
def Small (xs : List Node) : Prop := ∀ y ∈ xs, y.toNat < 131 * 2^121

theorem chain_shape (h : Hash) (lf c : Nat) (ends : List Node) :
    ∀ (n st : Nat) (x : Node), x.toNat < 131 * 2^121 →
      (evalWithAnswerFn h (chain lf c ends st n x)).length = n + 1 ∧
      Small (evalWithAnswerFn h (chain lf c ends st n x))
  | 0, _, x, hx => by
    refine ⟨rfl, ?_⟩
    intro y hy
    simp only [chain, evalWithAnswerFn_pure, List.mem_singleton] at hy
    exact hy ▸ hx
  | n + 1, st, x, hx => by
    have ih := chain_shape h lf c ends n (st + 1) (chainNodeOf (h (stepQuery lf c st ends x)))
      (chainNodeOf_lt _)
    simp only [chain, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons]
      exact congrArg (· + 1) ih.1
    · intro y hy
      rcases List.mem_cons.mp hy with e | e
      · exact e ▸ hx
      · exact ih.2 y e

theorem chains_shape (h : Hash) (lf : Nat) (co : List Nat) :
    ∀ (k c : Nat) (ends : List Node),
      (evalWithAnswerFn h (chains lf co k c ends)).length = k ∧
      ∀ j < k, ((evalWithAnswerFn h (chains lf co k c ends)).getD j []).length = width (c + j) ∧
        Small ((evalWithAnswerFn h (chains lf co k c ends)).getD j [])
  | 0, _, _ => ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | k + 1, c, ends => by
    have w1 : width c - 1 + 1 = width c := by simp only [width]; split <;> rfl
    simp only [chains, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    generalize hm : evalWithAnswerFn h (chain lf c ends 0 (width c - 1) (startOf co lf c)) = m
    have hc := chain_shape h lf c ends (width c - 1) 0 (startOf co lf c) (startOf_lt co lf c)
    rw [hm, w1] at hc
    have ih := chains_shape h lf co k (c + 1) (ends ++ [m.getLastD 0])
    refine ⟨by simp only [List.length_cons]; exact congrArg (· + 1) ih.1, ?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨hc.1, hc.2⟩
    | succ j =>
      have e := ih.2 j (by omega)
      simp only [List.getD_cons_succ]
      rw [show c + (j + 1) = c + 1 + j by omega]
      exact e

theorem leaf_shape (h : Hash) (lf : Nat) (co : List Nat) :
    (evalWithAnswerFn h (leafMarks lf co)).length = 22 ∧
      ∀ c < 22, ((evalWithAnswerFn h (leafMarks lf co)).getD c []).length = width c ∧
        Small ((evalWithAnswerFn h (leafMarks lf co)).getD c []) := by
  have s := chains_shape h lf co 22 0 []
  refine ⟨s.1, fun c hc => ?_⟩
  have e := s.2 c hc
  rw [Nat.zero_add] at e
  exact e

/-- The shape of a list of leaves. -/
def Shaped (xs : List Leaf) : Prop :=
  ∀ m ∈ xs, m.length = 22 ∧ ∀ c < 22, (m.getD c []).length = width c ∧ Small (m.getD c [])

theorem walk_shape (h : Hash) (sk : SecretKey) :
    ∀ (k i : Nat) (co : List Nat),
      (evalWithAnswerFn h (walk sk k i co)).length = k ∧ Shaped (evalWithAnswerFn h (walk sk k i co))
  | 0, _, _ => ⟨rfl, fun _ hm => absurd hm (List.not_mem_nil)⟩
  | k + 1, i, co => by
    simp only [walk, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    generalize evalWithAnswerFn h (refresh sk i co) = co'
    have ih := walk_shape h sk k (i + 1) co'
    refine ⟨by simp only [List.length_cons]; exact congrArg (· + 1) ih.1, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with e | e
    · have l := leaf_shape h i co'
      rw [e]
      exact l
    · exact ih.2 m e

theorem leaves_shape (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (leaves sk)).length = 412 ∧ Shaped (evalWithAnswerFn h (leaves sk)) :=
  walk_shape h sk 412 0 []

#print axioms visits_eq
#print axioms width_eq
#print axioms calls_chain
#print axioms calls_chains
#print axioms calls_leaf
#print axioms calls_seqM
#print axioms calls_coefs
#print axioms calls_walk
#print axioms leaves_calls
#print axioms chainNodeOf_lt
#print axioms startOf_lt
#print axioms chain_shape
#print axioms chains_shape
#print axioms leaf_shape
#print axioms walk_shape
#print axioms leaves_shape
end Alias29.U2752.Top
