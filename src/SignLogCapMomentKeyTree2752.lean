import Top2752Recovery
import Alias29TreeQueryFootprint

/-! # The concrete keygen tree has tag below 2 (`TreeQuery.Tree`)

See docs/reduction/SignLogCapMomentKey2752.md (g6r7). Every packet of the HT3 leaves, of the
first pass and of the recovery is a circuit (tag 0) or a PRF request (tag 1).

* `leaves_tree`, `firstPass_tree`, `fullPass_tree` (both passes), `root_scanFull_tree`,
  `cached_scanFull_tree`: `TreeQuery.Tree` for `Top.root Top.scanFull sk` and
  `Top.cached Top.scanFull sk`.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Contest (hQuery)
open Alias29.Images.FieldTree (Node wireF wireFold coefsM)
set_option autoImplicit false

theorem stepQuery_tree (lf c st : Nat) (ends : List Node) (x : Node) :
    TreeQuery.Tree (hQuery (stepQuery lf c st ends x)) := by
  unfold stepQuery
  split
  · unfold wireF
    exact TreeQuery.node _ _ _ _ _ _ _ _ _
  · unfold wireFold
    exact TreeQuery.node _ _ _ _ _ _ _ _ _

theorem chain_tree (lf c : Nat) (ends : List Node) :
    ∀ (n st : Nat) (x : Node), TreeQuery.Tree (chain lf c ends st n x) := by
  intro n
  induction n with
  | zero =>
    intro st x
    unfold chain
    exact .done _
  | succ n ih =>
    intro st x
    unfold chain
    exact (stepQuery_tree _ _ _ _ _).bind fun _ => (ih _ _).bind fun _ => .done _

theorem chains_tree (lf : Nat) (co : List Nat) : ∀ (k c : Nat) (ends : List Node), TreeQuery.Tree (chains lf co k c ends) := by
  intro k
  induction k with
  | zero =>
    intro c ends
    unfold chains
    exact .done _
  | succ k ih =>
    intro c ends
    unfold chains
    exact (chain_tree _ _ _ _ _ _).bind fun _ => (ih _ _).bind fun _ => .done _

theorem refresh_tree (sk : SecretKey) (i : Nat) (co : List Nat) : TreeQuery.Tree (refresh sk i co) := by
  unfold refresh
  split
  · unfold coefsM
    exact (TreeQuery.coefficients _ _ _ _ _).bind fun _ => .done _
  · exact .done _

theorem walk_tree (sk : SecretKey) : ∀ (k i : Nat) (co : List Nat), TreeQuery.Tree (walk sk k i co) := by
  intro k
  induction k with
  | zero =>
    intro i co
    unfold walk
    exact .done _
  | succ k ih =>
    intro i co
    unfold walk
    exact (refresh_tree _ _ _).bind fun _ => (chains_tree _ _ _ _ _).bind fun _ =>
      (ih _ _).bind fun _ => .done _

theorem leaves_tree (sk : SecretKey) : TreeQuery.Tree (leaves sk) := walk_tree sk _ _ _

/-! ### First pass -/

theorem tipP_tree (T : List (Node × Node × Node)) (j n : Nat) : TreeQuery.Tree (tipP T j n) := by
  unfold tipP tipQuery
  exact (TreeQuery.node _ _ _ _ _ _ _ _ _).bind fun _ => .done _

theorem askP_tree (j : Nat) (l r : St) (p : Nat × Nat) : TreeQuery.Tree (askP j l r p) := by
  unfold askP joinQuery
  exact (TreeQuery.node _ _ _ _ _ _ _ _ _).bind fun _ => .done _

theorem fillP_tree (j : Nat) {nl nr : St → OracleComp HashSpec (Bool × St)}
    (hl : ∀ st, TreeQuery.Tree (nl st)) (hr : ∀ st, TreeQuery.Tree (nr st)) :
    ∀ (f : Nat) (h : Half), TreeQuery.Tree (fillP j nl nr f h) := by
  intro f
  induction f with
  | zero =>
    intro h
    unfold fillP
    exact .done _
  | succ f ih =>
    intro h
    unfold fillP
    split
    · exact .done _
    · split
      · exact (hl _).bind fun x => by
          split
          · exact ih _
          · exact .done _
      · exact (hr _).bind fun x => by
          split
          · exact ih _
          · exact .done _

theorem nextP_tree (T : List (Node × Node × Node)) :
    ∀ (S : Shape) (st : St), TreeQuery.Tree (nextP T S st) := by
  intro S
  induction S with
  | tip j =>
    intro st
    cases st with
    | tip es =>
      unfold nextP
      split
      · exact (tipP_tree _ _ _).bind fun _ => .done _
      · exact .done _
    | join es l r s q =>
      unfold nextP
      exact .done _
  | join j tl tr ihl ihr =>
    intro st
    cases st with
    | tip es =>
      unfold nextP
      exact .done _
    | join es l r s q =>
      unfold nextP
      split
      · exact (fillP_tree _ ihl ihr _ _).bind fun x => by
          split
          · exact (askP_tree _ _ _ _).bind fun _ => .done _
          · exact .done _
      · exact .done _

theorem firstPass_tree (T : List (Node × Node × Node)) : TreeQuery.Tree (firstPass T) := by
  unfold firstPass
  exact (fillP_tree _ (nextP_tree T _) (nextP_tree T _) _ _).bind fun _ => .done _

/-! ### Recovery -/

theorem askB_tree (j : Nat) (le re : List Ent) (p : Nat × Nat) : TreeQuery.Tree (askB j le re p) := by
  unfold askB joinQuery
  exact (TreeQuery.node _ _ _ _ _ _ _ _ _).bind fun _ => .done _

theorem tipsB_tree (T : List (Node × Node × Node)) (j : Nat) :
    ∀ (m : Nat) (es : List Ent), TreeQuery.Tree (tipsB T j m es) := by
  intro m
  induction m with
  | zero =>
    intro es
    unfold tipsB
    exact .done _
  | succ m ih =>
    intro es
    unfold tipsB
    exact (tipP_tree _ _ _).bind fun _ => ih _

theorem moreB_tree (j n : Nat) (le re X Y : List Ent) :
    ∀ (fuel : Nat) (es : List Ent) (s : Nat) (q : List (Nat × Nat)),
      TreeQuery.Tree (moreB j n le re X Y fuel es s q) := by
  intro fuel
  induction fuel with
  | zero =>
    intro es s q
    unfold moreB
    exact .done _
  | succ fuel ih =>
    intro es s q
    unfold moreB
    split
    · exact .done _
    · split
      · exact (askB_tree _ _ _ _).bind fun _ => ih _ _ _
      · split
        · exact ih _ _ _
        · exact .done _

theorem useB_tree (j : Nat) (le re F : List Ent) :
    ∀ (ps : List (Nat × Nat)) (es : List Ent) (out : List Nat),
      TreeQuery.Tree (useB j le re F ps es out) := by
  intro ps
  induction ps with
  | nil =>
    intro es out
    unfold useB
    exact .done _
  | cons p ps ih =>
    intro es out
    unfold useB
    split
    · exact ih _ _
    · exact (askB_tree _ _ _ _).bind fun _ => ih _ _

theorem batchNode_tree (T : List (Node × Node × Node)) (j : Nat) (H : Heap) :
    TreeQuery.Tree (batchNode T j H) := by
  unfold batchNode
  split
  · exact (tipsB_tree _ _ _ _).bind fun _ => .done _
  · exact (moreB_tree _ _ _ _ _ _ _ _ _ _).bind fun _ => (useB_tree _ _ _ _ _ _ _).bind fun _ => .done _

theorem batchDown_tree (T : List (Node × Node × Node)) :
    ∀ (n : Nat) (H : Heap), TreeQuery.Tree (batchDown T n H) := by
  intro n
  induction n with
  | zero =>
    intro H
    unfold batchDown
    exact .done _
  | succ n ih =>
    intro H
    unfold batchDown
    exact (batchNode_tree _ _ _).bind fun _ => ih _

theorem recover_tree (T : List (Node × Node × Node)) (x : Half) : TreeQuery.Tree (recover T x) := by
  unfold recover
  exact (batchDown_tree _ _ _).bind fun _ => .done _

theorem fullPass_tree (T : List (Node × Node × Node)) : TreeQuery.Tree (fullPass T) := by
  unfold fullPass
  exact (firstPass_tree T).bind fun o => by
    cases o with
    | picked a b => exact .done _
    | retry x => exact recover_tree T x

/-! ### The consumers -/

theorem root_tree (s : Scan) (hs : ∀ T, TreeQuery.Tree (s.run T)) (sk : SecretKey) :
    TreeQuery.Tree (root s sk) := by
  unfold root
  exact (leaves_tree sk).bind fun _ => (hs _).map _

theorem cached_tree (s : Scan) (hs : ∀ T, TreeQuery.Tree (s.run T)) (sk : SecretKey) :
    TreeQuery.Tree (cached s sk) := by
  unfold cached
  exact (leaves_tree sk).bind fun _ => (hs _).map _

theorem scanFull_tree (T : List (Node × Node × Node)) : TreeQuery.Tree (scanFull.run T) :=
  fullPass_tree T

/-- **The concrete keygen tree**: `Tree (root scanFull sk)`. -/
theorem root_scanFull_tree (sk : SecretKey) : TreeQuery.Tree (root scanFull sk) :=
  root_tree scanFull scanFull_tree sk

theorem cached_scanFull_tree (sk : SecretKey) : TreeQuery.Tree (cached scanFull sk) :=
  cached_tree scanFull scanFull_tree sk

#print axioms leaves_tree
#print axioms firstPass_tree
#print axioms fullPass_tree
#print axioms root_scanFull_tree
#print axioms cached_scanFull_tree

end Alias29.U2752.Top
