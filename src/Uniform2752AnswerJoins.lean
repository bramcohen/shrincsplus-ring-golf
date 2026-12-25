import Uniform2752AnswerBits
import Uniform2752JoinTails

/-! Lower-tree child lists can depend on every unreserved answer and
the high bits of every reserved answer. Condition separately at each
join. The final partial residue block is charged only for selected
addresses, and the bound is summed once over the tree. -/

namespace Uniform2752.JoinTails
open Finset ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option autoImplicit false

structure Reads (X : Type) (i : Fin 3) (d : Fin 8) where
  pool : Pool X
  select : pool.View → Fixed i d pool.count

namespace Reads
variable {X : Type} {i : Fin 3} {d : Fin 8} (r : Reads X i d)

def short (g : X → BitVec 256) : Prop :=
  (r.select (r.pool.view g)).short (r.pool.low g)

def incomplete (g : X → BitVec 256) : Prop :=
  (r.select (r.pool.view g)).incomplete (r.pool.low g)

private theorem positive : 0 < 2^r.pool.width := by positivity

/-- The same padding permutation works for every choice of the two
lists. Choose them only from the high bits and unreserved answers. -/
def draw [Fintype X] : Draw i d (X → BitVec 256) :=
  let pad := residueDraw (a := r.pool.count) i d r.positive ∅ ∅
  { Prefix := r.pool.View × pad.Prefix
    prefixFinite := by let _ := pad.prefixFinite; exact inferInstance
    prefixNonempty := by have := pad.prefixNonempty; exact inferInstance
    addresses := r.pool.count
    Pad := pad.Pad
    finite := pad.finite
    inhabited := pad.inhabited
    split := (Equiv.prodCongr r.pool.split (Equiv.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
        (Equiv.prodCongr (Equiv.refl _) pad.split).trans (Equiv.prodAssoc _ _ _).symm
    left := fun z => (r.select z.1).left
    right := fun z => (r.select z.1).right }

variable [Fintype X]

theorem short_or_incomplete (g : X → BitVec 256) (h : r.short g) :
    r.draw.short g ∨ r.incomplete g := by
  by_cases bad : r.incomplete g
  · exact Or.inr bad
  left
  let x := r.select (r.pool.view g)
  have good := short_of_residues i d r.positive x.left x.right x.disjoint
    x.left_size.ge x.right_size.ge (r.pool.low g)
    (fun t ht => of_not_not fun no => bad ⟨t, ht, no⟩) h
  intro z
  change (residueDraw i d r.positive (r.select (r.pool.split g).1).left
    (r.select (r.pool.split g).1).right).test ((r.pool.split g).2, z)
  rw [Pool.split_apply]
  exact good z

variable [DecidableEq X]

theorem incomplete_le :
    pr r.incomplete ≤ 2^15 * (2^9 * (1 / 2^119)) := by
  rw [← pr_equiv r.pool.split.symm]
  apply pr_prod_le
  intro v
  have eq : ∀ f, r.incomplete (r.pool.split.symm (v, f)) ↔ (r.select v).incomplete f := by
    intro f
    have e := r.pool.split.apply_symm_apply (v, f)
    rw [Pool.split_apply] at e
    obtain ⟨view, low⟩ := Prod.mk.inj e
    unfold incomplete
    rw [view, low]
  rw [pr_congr eq]
  refine ((r.select v).incomplete_le r.positive).trans ?_
  have bound := r.pool.range_le
  gcongr
  exact_mod_cast bound

/-- Different sites may examine the same answers. In particular this
sum does not require independent sites or a common pool or bit width. -/
theorem any_incomplete_le (sites : Finset Site) (x : (j : sites) → Reads X i j.val.1) :
    pr (fun g => ∃ j, (x j).incomplete g) ≤ 1 / 2^87 := by
  have h := pr_exists univ (fun j => (x j).incomplete) _ fun j _ => (x j).incomplete_le
  simp only [mem_univ, true_and, card_univ, Fintype.card_coe] at h
  have hc : #sites ≤ 2^8 := (card_le_univ sites).trans (site_count.le.trans (by decide))
  refine h.trans ?_
  calc
    _ ≤ (2 : ℝ)^8 * (2^15 * (2^9 * (1 / 2^119))) := by
      gcongr
      exact_mod_cast hc
    _ = _ := by norm_num

/-- Supply this cover directly to the per-layer loss estimate. -/
def cover (sites : Finset Site) (x : (j : sites) → Reads X i j.val.1)
    (fail other : (X → BitVec 256) → Prop) (other_le : pr other ≤ 1 / 2^86)
    (covers : ∀ g, fail g → (∃ j, (x j).short g) ∨ other g) : Cover i fail where
  sites := sites
  draws := fun j => (x j).draw
  remainder := fun g => ∃ j, (x j).incomplete g
  remainder_le := any_incomplete_le sites x
  other := other
  other_le := other_le
  covers := by
    intro g h
    rcases covers g h with ⟨j, bad⟩ | rest
    · left
      exact ((x j).short_or_incomplete g bad).imp (fun s => ⟨j, s⟩) (fun s => ⟨j, s⟩)
    · exact Or.inr rest

/-- Bound the actual modulo tests. This leaves the separate allowance
for other failures available when composing with the offer scan. -/
theorem any_short_le (sites : Finset Site) (x : (j : sites) → Reads X i j.val.1) :
    pr (fun g => ∃ j, (x j).short g) ≤ 1 / 2^(exponent i - 8) := by
  let h := cover sites x (fun g => ∃ j, (x j).short g) (fun _ => False)
    (by simp [pr]) (fun _ hs => Or.inl hs)
  refine (pr_mono ?_).trans h.priced_le
  exact fun g hs => (h.covers g hs).resolve_right id

#print axioms short_or_incomplete
#print axioms any_incomplete_le
#print axioms cover
#print axioms any_short_le
end Reads
end
end Uniform2752.JoinTails
