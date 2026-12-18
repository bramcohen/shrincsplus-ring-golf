import Uniform2754TransportRank
namespace Uniform2754.Menu.Transport
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 550
variable {D I S : Type} [Fintype D] [DecidableEq D]

def original (t : Prefix D I S) (i : D) :=
  (t.marks i).a.val (t.marks i).d (t.marks i).a.selected

theorem admitted (t : Prefix D I S) : original t ∈ box t.excluded := by
  apply Fintype.mem_piFinset.mpr
  intro i
  simp [allowed,original,Prefix.excluded,Mark.excluded,Site.rivals]

theorem positive (v : Label) : 0 < mass v := by
  have h : (fiber v).Nonempty := ⟨preimage v,mem_filter.mpr ⟨mem_univ _,label_preimage _⟩⟩
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr h)) (by decide +kernel)

private theorem list_positive (xs : List Label) : 0 < (xs.map mass).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact mul_pos (positive x) ih

namespace QueueSite.Layout
variable {K : Type} [Fintype K] [DecidableEq K]
variable (w : Layout K) (a : K → Accepted) (u : Setup K S)

def ownerSlice (covers : ∀ j, w.addr a j ∈ ((w.build a u).trace (original (w.build a u))).2) :=
  w.slice a u _ (admitted _) covers

theorem owner_law (base : ∀ x y, u.base x = u.base y)
    (covers : ∀ j, w.addr a j ∈ ((w.build a u).trace (original (w.build a u))).2)
    {x : K × Coord → Label} (hx : x ∈ box (w.build a u).excluded) :
    let z := w.ownerSlice a u covers
    Slice.prob (z.cells x) / Slice.prob ((box z.t.excluded).biUnion z.cells) =
      ∏ j, mass (x j) / norm (z.t.excluded j) := by
  intro z
  have dis : Set.PairwiseDisjoint (↑(box z.t.excluded)) z.cells := by
    intro p hp q hq ne
    exact z.separate hp hq (w.distinct a u _ (admitted _) covers base ne)
  have total : Slice.prob ((box z.t.excluded).biUnion z.cells) =
      (∏ i, norm (z.t.excluded i)) * (z.fixed.map mass).prod := by
    rw [Slice.prob_union _ _ dis,Finset.sum_congr rfl (fun _ hy => z.contribution hy),←sum_mul]
    have eq : (∏ i, norm (z.t.excluded i)) = ∑ y ∈ box z.t.excluded, prior y :=
      prod_univ_sum (allowed z.t.excluded) (fun _ v => mass v)
    rw [eq]
  rw [total,z.contribution hx,mul_div_mul_right _ _ (list_positive z.fixed).ne',prod_div_distrib]
  rfl

#print axioms owner_law
end QueueSite.Layout
end
end Uniform2754.Menu.Transport
