import Top2752Scan

/-!
# The recovery pass of the 2,752 HT3 heap scan

Status: defines the recovery pass and proves root agreement only; it was never executed and has no reference; not shown: validity of the recovered trees, value bounds, a calls bound, or any tie to the image.

Statement.

* When the first pass ends in `Outcome.retry x` (no root pair, or a repeated value in some
  list), the image finishes every list in reverse heap order, children before parents.
  The first-pass state is laid out by heap node (`flatten`, `NodeB`), then `batchDown 822`
  treats nodes 823, 822, …, 2 (`batchNode`):
  - a leaf requests its remaining nonces up to 5 (`tipsB`);
  - a join first continues its lazy reads over the completed lists of its children
    (`moreB`, from its stored half-step and queue, up to its cap), which fixes its complete
    length; then it forms the matching pairs of the children's usable entries, left entry
    first (`pairsB`), at most its cap of them, reusing an entry of the complete list with the
    same two input indices and hashing the others (`useB`);
  - its usable entries are those whose value occurs once in its list (`loneB`).
  At the root the first matching pair of the two children's usable entries is selected
  (`rootPick`), otherwise there is no pair.
* `fullPass T` is the first pass, then this recovery on `retry`; `scanFull : Scan` is it in the
  interface of `Top2752Retained`, so `cached scanFull sk` is the retained top of both passes.
* `rootPick_agree`: a recovered pair agrees modulo `2^19` at the root, and
  `fullPass_agree`: so does any pair of `fullPass` (first pass by `firstPass_picked`).

What is tied to the image, by hand: the order and the per-node steps are read from the RV64
routines `_read`, `_pair`, `_batch` and `_offer` of generators/ht3_image_2752.py with
`top = True` (labels `batch_draw`, `finish_list`, `combine`, `old_pair`, `use`, `filter`,
`lone`), and the per-node steps are those of the 2,755 model `Alias29SrSpec.batchP`
(`tipsP`, `moreP`, `pairsP`, `useP`, `loneP`), which is recursive (left subtree, then right)
where the image goes in reverse heap order. No Python reference of this pass exists and none
of it was executed; no machine proof. Not here: validity of the recovered trees (as
`Top2752ScanValid` gives for the first pass) and bounds on the values.
-/

namespace Alias29.U2752.Top
open ShrincsGolf OracleComp
open Alias29.Contest (hQuery)
open Alias29.Images.FieldTree (Node merkleNodeOf)
set_option autoImplicit false

/-- One heap node during recovery: entries, half-step, queue, complete length, usable entries. -/
structure NodeB where
  es : List Ent
  s : Nat
  q : List (Nat × Nat)
  done : Nat
  use : List Nat

abbrev Heap := Nat → NodeB

def emptyNode : NodeB := ⟨[], 0, [], 0, []⟩

def setH (H : Heap) (j : Nat) (x : NodeB) : Heap := fun i => if i = j then x else H i

/-- The first-pass state laid out by heap node. -/
def flatten : Shape → St → Heap → Heap
  | .tip j, .tip es, H => setH H j ⟨es, 0, [], 0, []⟩
  | .join j sl sr, .join es l r s q, H => flatten sr r (flatten sl l (setH H j ⟨es, s, q, 0, []⟩))
  | _, _, H => H

def atE (es : List Ent) (i : Nat) : Node := (es.getD i default).v

def askB (j : Nat) (le re : List Ent) (p : Nat × Nat) : OracleComp HashSpec Ent := do
  let a ← hQuery (joinQuery j (atE le p.1) (atE re p.2))
  pure ⟨merkleNodeOf a, p.1, p.2⟩

/-- The remaining nonces of leaf `j`. -/
def tipsB (T : List (Node × Node × Node)) (j : Nat) : Nat → List Ent → OracleComp HashSpec (List Ent)
  | 0, es => pure es
  | m + 1, es => do
    let e ← tipP T j es.length
    tipsB T j m (es ++ [e])

/-- The lazy reads of join `j` continued over the complete lists `X`, `Y` of its children. -/
def moreB (j n : Nat) (le re X Y : List Ent) :
    Nat → List Ent → Nat → List (Nat × Nat) → OracleComp HashSpec (List Ent)
  | 0, es, _, _ => pure es
  | fuel + 1, es, s, q =>
    if n ≤ es.length then pure es
    else match q with
      | p :: q' => do
        let e ← askB j le re p
        moreB j n le re X Y fuel (es ++ [e]) s q'
      | [] =>
        if s < X.length + Y.length then moreB j n le re X Y fuel es (s + 1) (newP j X Y s)
        else pure es

/-- Matching pairs of usable entries, in the order of the left entries, then the right. -/
def pairsB (j : Nat) (le re : List Ent) (L R : List Nat) : List (Nat × Nat) :=
  L.flatMap fun x => (R.filter fun y => agree j (atE le x) (atE re y)).map fun y => (x, y)

/-- Entries for the pairs: an entry of the complete list `F` with the same indices, else a new
one. Their indices are collected in `out`. -/
def useB (j : Nat) (le re F : List Ent) :
    List (Nat × Nat) → List Ent → List Nat → OracleComp HashSpec (List Ent × List Nat)
  | [], es, out => pure (es, out)
  | p :: ps, es, out =>
    match F.findIdx? fun e => e.li == p.1 && e.ri == p.2 with
    | some i => useB j le re F ps es (out ++ [i])
    | none => do
      let e ← askB j le re p
      useB j le re F ps (es ++ [e]) (out ++ [es.length])

/-- The entries of `out` whose value occurs once in `es`. -/
def loneB (es : List Ent) (out : List Nat) : List Nat :=
  out.filter fun i => (es.map Ent.v).count (es.getD i default).v == 1

/-- Finish node `j`, its children being finished. -/
def batchNode (T : List (Node × Node × Node)) (j : Nat) (H : Heap) : OracleComp HashSpec Heap :=
  if 412 ≤ j then do
    let es ← tipsB T j (5 - (H j).es.length) (H j).es
    pure (setH H j ⟨es, (H j).s, (H j).q, es.length, loneB es (List.range es.length)⟩)
  else do
    let L := H (2 * j)
    let R := H (2 * j + 1)
    let F ← moreB j (capAt j) L.es R.es (L.es.take L.done) (R.es.take R.done)
      (capAt j + L.done + R.done) (H j).es (H j).s (H j).q
    let r ← useB j L.es R.es F ((pairsB j L.es R.es L.use R.use).take (capAt j)) F []
    pure (setH H j ⟨r.1, (H j).s, (H j).q, F.length, loneB r.1 r.2⟩)

/-- Nodes `n + 1, n, …, 2` (as `n + 1 = 823` for `batchDown 822`), in that order. -/
def batchDown (T : List (Node × Node × Node)) : Nat → Heap → OracleComp HashSpec Heap
  | 0, H => pure H
  | n + 1, H => do
    let H' ← batchNode T (n + 2) H
    batchDown T n H'

/-- The selected tree below entry `i` of node `j`. -/
def pickH (H : Heap) : Nat → Nat → Nat → Tree
  | 0, j, i => .low (atE (H j).es i) j i
  | f + 1, j, i =>
    if 412 ≤ j then .low (atE (H j).es i) j i
    else
      let e := (H j).es.getD i default
      .up e.v j (pickH H f (2 * j) e.li) (pickH H f (2 * j + 1) e.ri)

def rootPick (H : Heap) : Option (Tree × Tree) :=
  ((pairsB 1 (H 2).es (H 3).es (H 2).use (H 3).use).head?).map fun p =>
    (pickH H 9 2 p.1, pickH H 9 3 p.2)

/-- The recovery pass from a first-pass state. -/
def recover (T : List (Node × Node × Node)) (x : Half) : OracleComp HashSpec (Option (Tree × Tree)) := do
  let H ← batchDown T 822 (flatten rootShapes.2 x.r (flatten rootShapes.1 x.l fun _ => emptyNode))
  pure (rootPick H)

/-- Both passes. -/
def fullPass (T : List (Node × Node × Node)) : OracleComp HashSpec (Option (Tree × Tree)) := do
  let o ← firstPass T
  match o with
  | .picked a b => pure (some (a, b))
  | .retry x => recover T x

def scanFull : Scan where
  Out := Tree × Tree
  run := fullPass
  pair o := (o.1.val, o.2.val)

/-! ### Root agreement -/

theorem pickH_val (H : Heap) : ∀ (f j i : Nat), (pickH H f j i).val = atE (H j).es i
  | 0, _, _ => rfl
  | f + 1, j, i => by
    unfold pickH
    split
    · rfl
    · rfl

theorem pairsB_agree (j : Nat) (le re : List Ent) (L R : List Nat) :
    ∀ p ∈ pairsB j le re L R, agree j (atE le p.1) (atE re p.2) = true := by
  intro p hp
  obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (List.mem_filter.mp hy).2

theorem rootPick_agree (H : Heap) {a b : Tree} (e : rootPick H = some (a, b)) :
    a.val.toNat % 2^120 % 2^19 = b.val.toNat % 2^120 % 2^19 := by
  unfold rootPick at e
  obtain ⟨p, hp, hab⟩ := Option.map_eq_some_iff.mp e
  cases hab
  have ag := pairsB_agree 1 _ _ _ _ p (List.mem_of_mem_head? hp)
  rw [pickH_val, pickH_val]
  have m : modulus 1 = 2^19 := rfl
  unfold agree at ag
  rw [m] at ag
  exact beq_iff_eq.mp ag

theorem fullPass_agree (h : Hash) (T : List (Node × Node × Node)) {a b : Tree}
    (e : evalWithAnswerFn h (fullPass T) = some (a, b)) :
    a.val.toNat % 2^120 % 2^19 = b.val.toNat % 2^120 % 2^19 := by
  unfold fullPass at e
  rw [evalWithAnswerFn_bind] at e
  generalize ho : evalWithAnswerFn h (firstPass T) = o at e
  cases o with
  | picked a' b' =>
    rw [evalWithAnswerFn_pure] at e
    cases e
    exact (firstPass_picked h T ho).2.2
  | retry x =>
    unfold recover at e
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
    exact rootPick_agree _ e

end Alias29.U2752.Top
