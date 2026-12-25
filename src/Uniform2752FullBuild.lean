import Uniform2752PackedFull
import Uniform2752CoverOtherLow
import Uniform2752FullJoinFacts

/-! Draft, not built (no toolchain). Builds the data of `CoverPlugSpec` (branch amine-coverplug)
for the lower tree `i` from ONE named hypothesis structure, `FullJoinBuild`.

`CoverPlug` is not on main, so the minimal spec is restated locally as `PlugSpec` (same fields as
`CoverPlugSpec`; `plug_card_le`, `plug_n_le` copy its two lemmas).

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
  n_eq : ∀ k, (rf k).n = ((FullFacts.fulls (ht i))[k.1]'k.2).2.1
  leaf_t : ∀ k, ((FullFacts.fulls (ht i))[k.1]'k.2).1 = true → Fin 4
  leaf_w : ∀ k (h : ((FullFacts.fulls (ht i))[k.1]'k.2).1 = true),
    (rf k).pool.width = Alias29.U2752.LeafAnswer.width (leaf_t k h)
  parent_w : ∀ k, ((FullFacts.fulls (ht i))[k.1]'k.2).1 = false → (rf k).pool.width ≤ 120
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

/-- Local restatement of `CoverPlugSpec` (branch amine-coverplug), same fields. -/
structure PlugSpec (X : Type) [Fintype X] [DecidableEq X] (i : Fin 3) (Φ : Type)
    [Fintype Φ] where
  x : (j : sites i) → Reads X i j.val.1
  rf : Φ → FullReads X
  idx : Φ → Fin (FullFacts.fulls (ht i)).length
  idx_inj : Function.Injective idx
  n_eq : ∀ f, (rf f).n = ((FullFacts.fulls (ht i))[(idx f).1]'(idx f).2).2.1
  val : (j : sites i) → (X → BitVec 256) → Fin (x j).pool.count → ℕ
  hp : ∀ j, Packed (x j) (val j)
  fval : (f : Φ) → (X → BitVec 256) → Fin (rf f).pool.count → ℕ
  hfp : ∀ f, (rf f).Packed (fval f)
  fail : (X → BitVec 256) → Prop
  covers : ∀ g, fail g → (∃ j, (x j).short g) ∨
    ((∃ j, (x j).realClash (val j) g) ∨ ∃ f, (rf f).realClash (fval f) g)

section Build
variable {X : Type} [Fintype X] [DecidableEq X] {i : Fin 3}

/-- Every field of the spec except `fail`/`covers` comes from `FullJoinBuild`; `Φ` is the index
type of the `fulls` list, `idx = id`. -/
def FullJoinBuild.toSpec {x : (j : sites i) → Reads X i j.val.1} (b : FullJoinBuild X i x)
    (fail : (X → BitVec 256) → Prop)
    (covers : ∀ g, fail g → (∃ j, (x j).short g) ∨
      ((∃ j, (x j).realClash (b.val j) g) ∨ ∃ f, (b.rf f).realClash (b.fval f) g)) :
    PlugSpec X i (Fin (FullFacts.fulls (ht i)).length) where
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

variable {Φ : Type} [Fintype Φ]

theorem plug_card_le (s : PlugSpec X i Φ) : Fintype.card Φ ≤ 1023 :=
  calc Fintype.card Φ ≤ Fintype.card (Fin (FullFacts.fulls (ht i)).length) :=
        Fintype.card_le_of_injective s.idx s.idx_inj
    _ = (FullFacts.fulls (ht i)).length := Fintype.card_fin _
    _ ≤ 1023 := FullFacts.fulls_length_le i

theorem plug_n_le (s : PlugSpec X i Φ) (f : Φ) : (s.rf f).n ≤ 9 := by
  rw [s.n_eq f]
  exact FullFacts.fulls_n_le i _ (List.getElem_mem (s.idx f).2)

def PlugSpec.cover (s : PlugSpec X i Φ) : Cover i s.fail :=
  coverOfLowAllPacked (i := i) s.x s.rf (plug_card_le s) (plug_n_le s) s.val s.hp s.fval s.hfp
    s.fail s.covers

end Build

#print axioms siteVal_packed
#print axioms fullVal_packed
#print axioms FullJoinBuild.hfp
#print axioms FullJoinBuild.hp
#print axioms FullJoinBuild.toSpec
#print axioms plug_card_le
#print axioms plug_n_le
#print axioms PlugSpec.cover

end
end Uniform2752.LowClash
