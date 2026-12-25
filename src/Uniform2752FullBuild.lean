import Uniform2752PackedFull
import Uniform2752CoverOtherLow
import Uniform2752FullJoinFacts
import Uniform2752CoverPlug

/-! Built in isolation before landing. Builds the data of `CoverPlugSpec` (branch amine-coverplug)
for the lower tree `i` from ONE named hypothesis structure, `FullJoinBuild`.

`CoverPlug` is on main: `toSpec` returns its `CoverPlugSpec`.

Finding: main has no lemma linking a full join of `Trees.ht i` (a `Shape.join 1 n t a b`, which
carries only widths) to addresses of the real table: `Trees.Shape` has no addresses and no
view-determined selection. So the construction cannot be derived from main. What it needs is
exactly `FullJoinBuild`:
 (1) for the `k`-th entry of `FullFacts.fulls (ht i)` a `FullReads` `rf k` with `n` equal to the
     entry's child width (`n_eq`);
 (2) a bottom entry (flag `true`, both children leaves) reads leaf answers: pool width is
     `LeafAnswer.width t` for some leaf layer `t` (`leaf_t`, `leaf_w`);
 (3) a parent entry (flag `false`) reads `parent` words: pool width `≤ 120` (`parent_w`);
 (4) each charged site's pool is one of the two kinds (`site_kind`).
From these, `idx` (the identity on `Fin length`), `idx_inj`, `n_eq`, `fval`, `hfp`, `val`, `hp`
are all supplied by `packed_leaf` / `packed_parent`. `fail` and `covers` stay hypotheses. -/

namespace Uniform2752.LowClash
open Uniform2752.JoinTails Uniform2752.Trees
set_option autoImplicit false
noncomputable section
open scoped Classical

/-- A pool's node kind: leaf answers at layer `t` (width exactly `LeafAnswer.width t`) or
`parent` words (width `≤ 120`). -/
inductive NodeKind (w : ℕ) : Type where
  | leaf (t : Fin 4) (h : w = Alias29.U2752.LeafAnswer.width t) : NodeKind w
  | parent (h : w ≤ 120) : NodeKind w

section Vals
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3} {d : Fin 8}

/-- Node value at a charged site. -/
def siteVal (r : Reads X i d) : NodeKind r.pool.width →
    (X → BitVec 256) → Fin r.pool.count → ℕ
  | .leaf t _ => fun g a => (Alias29.U2752.LeafAnswer.node t (g (r.pool.addr a))).toNat
  | .parent _ => fun g a => (Alias29.U2752.PathMerge.parent (g (r.pool.addr a))).toNat

theorem siteVal_packed (r : Reads X i d) (k : NodeKind r.pool.width) :
    Packed r (siteVal r k) := by
  cases k with
  | leaf t h => exact packed_leaf r t h
  | parent h => exact packed_parent r h

/-- Node value at a full join, from its kind. -/
def fullVal (r : FullReads X) : NodeKind r.pool.width →
    (X → BitVec 256) → Fin r.pool.count → ℕ
  | .leaf t _ => fun g a => (Alias29.U2752.LeafAnswer.node t (g (r.pool.addr a))).toNat
  | .parent _ => fun g a => (Alias29.U2752.PathMerge.parent (g (r.pool.addr a))).toNat

theorem fullVal_packed (r : FullReads X) (k : NodeKind r.pool.width) :
    r.Packed (fullVal r k) := by
  cases k with
  | leaf t h => exact r.packed_leaf t h
  | parent h => exact r.packed_parent h

end Vals

/-- The single hypothesis: how the real full joins of tree `i` (and the charged sites `x`) read
the table. NOT provable from main: `Trees.Shape` carries widths only. -/
structure FullJoinBuild (X : Type) [Fintype X] [DecidableEq X] (i : Fin 3)
    (x : (j : sites i) → Reads X i j.val.1) where
  rf : Fin (FullFacts.fulls (ht i)).length → FullReads X
  n_eq : ∀ k : Fin (FullFacts.fulls (ht i)).length, (rf k).n = ((FullFacts.fulls (ht i))[k.1]'k.2).2.1
  leaf_t : ∀ k : Fin (FullFacts.fulls (ht i)).length, ((FullFacts.fulls (ht i))[k.1]'k.2).1 = true → Fin 4
  leaf_w : ∀ (k : Fin (FullFacts.fulls (ht i)).length) (h : ((FullFacts.fulls (ht i))[k.1]'k.2).1 = true),
    (rf k).pool.width = Alias29.U2752.LeafAnswer.width (leaf_t k h)
  parent_w : ∀ k : Fin (FullFacts.fulls (ht i)).length, ((FullFacts.fulls (ht i))[k.1]'k.2).1 = false → (rf k).pool.width ≤ 120
  site_kind : ∀ j, NodeKind (x j).pool.width

namespace FullJoinBuild
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3}
  {x : (j : sites i) → Reads X i j.val.1} (b : FullJoinBuild X i x)

/-- The kind of the `k`-th full join, from the flag of its entry. -/
def kind (k : Fin (FullFacts.fulls (ht i)).length) : NodeKind (b.rf k).pool.width :=
  if h : ((FullFacts.fulls (ht i))[k.1]'k.2).1 = true then
    .leaf (b.leaf_t k h) (b.leaf_w k h)
  else
    .parent (b.parent_w k (by simpa using h))

def fval (k : Fin (FullFacts.fulls (ht i)).length) :
    (X → BitVec 256) → Fin (b.rf k).pool.count → ℕ :=
  fullVal (b.rf k) (b.kind k)

theorem hfp (k : Fin (FullFacts.fulls (ht i)).length) : (b.rf k).Packed (b.fval k) :=
  fullVal_packed (b.rf k) (b.kind k)

def val (j : sites i) : (X → BitVec 256) → Fin (x j).pool.count → ℕ :=
  siteVal (x j) (b.site_kind j)

theorem hp (j : sites i) : Packed (x j) (b.val j) :=
  siteVal_packed (x j) (b.site_kind j)

end FullJoinBuild

section Build
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3}

/-- Every field of the spec except `fail`/`covers` comes from `FullJoinBuild`; `Φ` is the index
type of the `fulls` list, `idx = id`. -/
def FullJoinBuild.toSpec {x : (j : sites i) → Reads X i j.val.1} (b : FullJoinBuild X i x)
    (fail : (X → BitVec 256) → Prop)
    (covers : ∀ g, fail g → (∃ j, (x j).short g) ∨
      ((∃ j, (x j).realClash (b.val j) g) ∨ ∃ f, (b.rf f).realClash (b.fval f) g)) :
    CoverPlugSpec X i (Fin (FullFacts.fulls (ht i)).length) where
  x := x
  rf := b.rf
  idx := id
  idx_inj := Function.injective_id
  n_eq := b.n_eq
  val := b.val
  hp := b.hp
  fval := b.fval
  hfp := b.hfp
  fail := fail
  covers := covers

/-- The cover of lower tree `i` from a `FullJoinBuild` plus the failure event and its inclusion. -/
def FullJoinBuild.cover {x : (j : sites i) → Reads X i j.val.1} (b : FullJoinBuild X i x)
    (fail : (X → BitVec 256) → Prop)
    (covers : ∀ g, fail g → (∃ j, (x j).short g) ∨
      ((∃ j, (x j).realClash (b.val j) g) ∨ ∃ f, (b.rf f).realClash (b.fval f) g)) :
    Cover i fail :=
  (b.toSpec fail covers).cover

end Build

#print axioms siteVal_packed
#print axioms fullVal_packed
#print axioms FullJoinBuild.hfp
#print axioms FullJoinBuild.hp
#print axioms FullJoinBuild.toSpec
#print axioms FullJoinBuild.cover

end
end Uniform2752.LowClash
