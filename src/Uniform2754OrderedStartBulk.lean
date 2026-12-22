import Uniform2754OrderedStartPin
import Uniform2754OrderedStartMarked

namespace Uniform2754.OrderedStart.Pivot
open Finset
open _root_.Short2755.Primary.RootGame.Alias29
open Reentry Contacts
noncomputable section
set_option maxHeartbeats 2000000
set_option Elab.async false

variable {X I J : Type} [DecidableEq I] [DecidableEq J]
    {d b : ℕ} {p : X → Contacts.Path} {S : Finset X} {M : ℚ}

/-- Aggregate any nonnegative suffix price depending on relative positions.
The total price per active owner set is bounded by the same number C.
The correction uses marked slots, including when owners recur. -/
theorem bulk {E : Type} (Q : Finset I) (A : Finset J) (h : ℕ)
    (last : I → ℕ) (depth : J → ℕ) (slot : I → J) (owner : J → I)
    (live : ∀ i ∈ Q, 0 < last i →
      slot i ∈ A ∧ owner (slot i) = i ∧ depth (slot i) = last i)
    (lo : d ≤ b) (hi : b ≤ 44) (hl : ∀ i ∈ Q, d + last i ≤ b)
    (old : Sparse p blank S d M) (hm : 0 < M)
    {y : Site} (start : ∀ x ∈ S, (p x).site d = y)
    (f : I → X → Contacts.Path) (U : I → Finset X) (N : I → ℚ) (Y : I → Site)
    (prior : ∀ i ∈ Q, Sparse (f i) blank (U i) (d+last i) (N i))
    (pos : ∀ i ∈ Q, 0 < N i)
    (marks : ∀ i ∈ Q, ∀ x ∈ U i, (f i x).site (d+last i) = Y i)
    (events : Finset I → Finset E) (δ : Finset I → E → I → Site)
    (price : Finset I → E → ℚ) {C : ℚ} (hc : 0 ≤ C)
    (nn : ∀ R ∈ Q.powersetCard h, ∀ e ∈ events R, 0 ≤ price R e)
    (budget : ∀ R ∈ Q.powersetCard h, ∑ e ∈ events R, price R e ≤ C) :
    ∑ R ∈ Q.powersetCard h, ∑ e ∈ events R, price R e *
      ∑ z, weight p S M b z * ∏ i ∈ R, weight (f i) (U i) (N i) b (z + δ R e i) ≤
      C * base (b-d) ^ h * ((Q.card.choose h : ℚ) +
        corrections Q.card h A (fun j => excess (b-d) (depth j))) := by
  let x := fun i => excess (b-d) (last i)
  have active (i : I) (hi : i ∈ Q) (h : x i ≠ 0) :
      slot i ∈ A ∧ owner (slot i) = i ∧ excess (b-d) (depth (slot i)) = x i := by
    have hpos : 0 < last i := by
      by_contra! z
      apply h
      simp [x,excess,show min (b-d) 11 + last i - (b-d) = 0 by omega]
    obtain ⟨a,o,e⟩ := live i hi hpos
    exact ⟨a,o,congrArg (excess (b-d)) e⟩
  have bound := marked Q A h x (fun j => excess (b-d) (depth j))
    (fun _ _ => excessNN _ _) slot owner active
  refine le_trans ?_ (mul_le_mul_of_nonneg_left bound
    (mul_nonneg hc (pow_nonneg (baseNN _) _)))
  rw [mul_sum]
  apply sum_le_sum
  intro R hr
  obtain ⟨sub,card⟩ := mem_powersetCard.mp hr
  have nnf : 0 ≤ factor x R := add_nonneg zero_le_one
    (sum_nonneg fun T ht => extraNN (S:=R) (x:=x) (fun _ _ => excessNN _ _)
      (mem_powerset.mp (mem_filter.mp ht).1))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (budget R hr)
    (mul_nonneg (pow_nonneg (baseNN _) _) nnf))
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  apply mul_le_mul_of_nonneg_left _ (nn R hr e he)
  rw [←card]
  exact sparseRelative R last lo hi (fun i h => hl i (sub h)) old hm start f U N Y
    (δ R e) (fun i h => prior i (sub h)) (fun i h => pos i (sub h))
    (fun i h => marks i (sub h))

#print axioms bulk
end
end Uniform2754.OrderedStart.Pivot
