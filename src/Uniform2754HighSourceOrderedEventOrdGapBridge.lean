import Uniform2754HighSourceOrderedEventOrdGapNeighbor

/-! A full gap can be paid by an unused pair of extension lengths.
For a single site with price u, give both ends a price w with
w*w ≥ β*u. This avoids putting the whole extra bond on one end. -/
namespace Uniform2754.GapTransfer.Bridge
noncomputable section

open Finset

/-- Nonempty lower limits l,r permit requirements at either end.
The chosen pair i,j need only lie outside the vacancy sum. -/
theorem cover {n l r i j : ℕ} (hi : i ∈ Icc l n) (hj : j ∈ Icc r n)
    (ht : n ≤ i+j) {p q : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    {full : ℝ} (h : full ≤ p i * q j) :
    (∑ x ∈ (Icc l n ×ˢ Icc r n).filter (fun x => x.1 + x.2 < n),
        p x.1 * q x.2) + full ≤
      (∑ a ∈ Icc l n, p a) * ∑ b ∈ Icc r n, q b := by
  let D := Icc l n ×ˢ Icc r n
  let S := D.filter (fun x => x.1 + x.2 < n)
  let f := fun x : ℕ × ℕ => p x.1 * q x.2
  have ha : (i,j) ∈ D := mem_product.mpr ⟨hi,hj⟩
  have hn : (i,j) ∉ S := fun hx => (not_lt.mpr ht) (mem_filter.mp hx).2
  have hs : insert (i,j) S ⊆ D := insert_subset ha (filter_subset _ _)
  calc
    _ ≤ f (i,j) + ∑ x ∈ S, f x := by rw [add_comm]; exact add_le_add_left h _
    _ = ∑ x ∈ insert (i,j) S, f x := (sum_insert hn).symm
    _ ≤ ∑ x ∈ D, f x := sum_le_sum_of_subset_of_nonneg hs
      (fun x _ _ => mul_nonneg (hp _) (hq _))
    _ = _ := by simp only [D,f,sum_product,sum_mul,mul_sum]; exact sum_comm

/-- Both sums keep their length-one term even if the vacant
option at one end has been removed. -/
theorem singleton {l r : ℕ} (hl : l ≤ 1) (hr : r ≤ 1)
    {p q : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k)
    {β u w : ℝ} (hw : 0 ≤ w) (hs : β * u ≤ w * w)
    (h₁ : w ≤ p 1) (h₂ : w ≤ q 1) :
    (∑ x ∈ (Icc l 1 ×ˢ Icc r 1).filter (fun x => x.1 + x.2 < 1),
        p x.1 * q x.2) + β * u ≤
      (∑ a ∈ Icc l 1, p a) * ∑ b ∈ Icc r 1, q b :=
  cover (mem_Icc.mpr ⟨hl,le_rfl⟩) (mem_Icc.mpr ⟨hr,le_rfl⟩)
    (by decide) hp hq (hs.trans (mul_le_mul h₁ h₂ hw (hp 1)))

#print axioms singleton
end
end Uniform2754.GapTransfer.Bridge
