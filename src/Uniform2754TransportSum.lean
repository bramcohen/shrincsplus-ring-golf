import Uniform2754TransportPay
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 550

variable {I D S : Type} [Fintype D] [DecidableEq D]
abbrev Table := Cell → Answer

/-- One exposed history. The order of the first reads is fixed once, at
the reference point. Witness tables may differ on every unread cell. -/
structure Slice (D I S : Type) [Fintype D] [DecidableEq D] where
  t : Prefix D I S
  anchor : D → Label
  good : anchor ∈ box t.excluded
  table : (D → Label) → Table
  hidden : Read I → Bool
  tag : Read I → Label ⊕ D
  fixed : List Label
  layout : ((t.trace anchor).2.map tag).Perm
    (fixed.map Sum.inl ++ (univ : Finset D).toList.map Sum.inr)
  matchAt : ∀ x ∈ box t.excluded, ∀ i ∈ (t.trace anchor).2,
    label (table x (t.cell x i)) = evalTag x (tag i)
  visibleAt : ∀ x ∈ box t.excluded, ∀ i ∈ (t.trace anchor).2,
    t.visible x i = output hidden i (evalTag x (tag i))

namespace Slice
variable (z : Slice D I S)
def cells (x : D → Label) : Finset Table :=
  (fetch z.t.ctrl (z.t.cell x) (output z.hidden)).histories (z.table x) z.t.fuel (z.t.start,[])

def prob (v : Finset Table) : ℚ := (v.card : ℚ) / Fintype.card Table

theorem contribution {x : D → Label} (hx : x ∈ box z.t.excluded) :
    prob (z.cells x) = prior x * (z.fixed.map mass).prod := by
  have h := z.t.identical hx z.good
  exact z.t.factor x (z.table x) z.hidden z.tag z.fixed
    (by rw [h]; exact z.matchAt x hx) (by rw [h]; exact z.visibleAt x hx)
    (by rw [h]; exact z.layout)

theorem prob_union {A : Type} (s : Finset A) (f : A → Finset Table)
    (dis : Set.PairwiseDisjoint (↑s) f) :
    prob (s.biUnion f) = ∑ i ∈ s, prob (f i) := by
  unfold prob
  rw [card_biUnion dis,Nat.cast_sum,sum_div]

variable {Ω : Type} [Fintype Ω]
def group (z : Ω → Slice D I S) (x : D → Label) := univ.biUnion (fun w => (z w).cells x)

theorem conditional (z : Ω → Slice D I S) (E : D → Finset Label)
    (fixed : ∀ w, (z w).t.excluded = E)
    (dis : ∀ x ∈ box E, Set.PairwiseDisjoint (↑(univ : Finset Ω)) (fun w => (z w).cells x))
    (apart : Set.PairwiseDisjoint (↑(box E)) (group z))
    {x : D → Label} (hx : x ∈ box E)
    (hp : 0 < prob ((box E).biUnion (group z))) :
    prob (group z x) / prob ((box E).biUnion (group z)) =
      ∏ j, mass (x j) / norm (E j) := by
  let wt := fun w : Ω => ((z w).fixed.map mass).prod
  have val : ∀ y ∈ box E, prob (group z y) = prior y * ∑ w, wt w := by
    intro y hy
    rw [group,prob_union _ _ (dis y hy),mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    exact (z w).contribution (by rwa [fixed])
  have total : prob ((box E).biUnion (group z)) =
      (∏ j, norm (E j)) * ∑ w, wt w := by
    rw [prob_union _ _ apart,Finset.sum_congr rfl val,←sum_mul]
    have eq : (∏ i, norm (E i)) = ∑ y ∈ box E, prior y :=
      prod_univ_sum (allowed E) (fun _ v => mass v)
    rw [eq]
  rw [total] at hp ⊢
  rw [val x hx,mul_div_mul_right _ _ (right_ne_zero_of_mul hp.ne'),prod_div_distrib]
  rfl

#print axioms conditional
end Slice
end
end Uniform2754.Menu.Transport
