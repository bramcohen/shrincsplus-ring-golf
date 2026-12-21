import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-! Extension prices when at least one end of a gap requires
a nonempty adjacent run. -/
namespace Uniform2754.GapTransfer.Neighbor
noncomputable section

open Finset

/-- The two runs meet when their total length is n. The full gap
has one extra bond. If both ends require a neighbor, use l = r = 1
and n ≥ 2. This prevents charging the same single site twice. -/
theorem extensions {n l r : ℕ} (hlen : l + r ≤ n)
    {p q : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {b full : ℝ} (hb : 1 ≤ b) (hf : full ≤ p (n-r) * q r) :
    (∑ x ∈ (Icc l n ×ˢ Icc r n).filter (fun x => x.1 + x.2 < n),
        p x.1 * q x.2) + b * full ≤
      b * ((∑ i ∈ Icc l n, p i) * ∑ j ∈ Icc r n, q j) := by
  let D := Icc l n ×ˢ Icc r n
  let S := D.filter (fun x => x.1 + x.2 < n)
  let a := (n-r,r)
  let f := fun x : ℕ × ℕ => p x.1 * q x.2
  have hpos (x) : 0 ≤ f x := mul_nonneg (hp _) (hq _)
  have ha : a ∈ D := by
    simp only [a,D,mem_product,mem_Icc]
    omega
  have hnot : a ∉ S := by
    simp only [a,S,mem_filter]
    omega
  have hsub : insert a S ⊆ D := insert_subset ha (filter_subset _ _)
  have hsum : (∑ x ∈ S, f x) + full ≤ ∑ x ∈ D, f x := by
    calc
      _ ≤ f a + ∑ x ∈ S, f x := by rw [add_comm]; exact add_le_add_left hf _
      _ = ∑ x ∈ insert a S, f x := (sum_insert hnot).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hpos x)
  have htotal : (∑ x ∈ D, f x) =
      (∑ i ∈ Icc l n, p i) * ∑ j ∈ Icc r n, q j := by
    simp only [D,f,sum_product,sum_mul,mul_sum]
    exact sum_comm
  rw [← htotal]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hb))
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (sum_nonneg fun x _ => hpos x) hb) le_rfl

#print axioms extensions
end
end Uniform2754.GapTransfer.Neighbor
