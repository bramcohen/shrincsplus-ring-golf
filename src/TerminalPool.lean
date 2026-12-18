import Scheduled
namespace Short2755.Primary.RootBudget
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
set_option maxHeartbeats 5000000
noncomputable section

theorem combine {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    price (x+y) ≤ price x + price y + x*y/(2*d .equal) := by
  have hd := (repricing .equal).1
  have a : clip x ≤ x := min_le_left _ _
  have b : clip y ≤ y := min_le_left _ _
  have h := mul_le_mul a b (show 0 ≤ clip y from le_min hy (by positivity)) hx
  apply (optimal (add_le_add a b)).trans
  unfold price
  field_simp
  nlinarith only [h]

variable {A I : Type} [Fintype A] [DecidableEq I]
def mu (f : I → A → ℚ) (i : I) := umean A (f i)
def cost (s : Finset I) (f : I → A → ℚ) :=
  umean A (fun a => price (∑ i ∈ s, f i a))
def bound (s : Finset I) (f : I → A → ℚ) :=
  (∑ i ∈ s, umean A (fun a => price (f i a))) +
    ((∑ i ∈ s, mu f i)^2 - ∑ i ∈ s, (mu f i)^2)/(4*d .equal)

-- A single variable per terminal owner. Its value includes every
-- contributing path. No product assumption within that owner.
theorem grouped (s : Finset I) (f : I → A → ℚ)
    (nn : ∀ i a, 0 ≤ f i a)
    (joint : ∀ i j, i ≠ j → umean A (fun a => f i a * f j a) ≤ mu f i * mu f j) :
    cost s f ≤ bound s f := by
  induction s using Finset.induction_on with
  | empty =>
    have z : price 0 = 0 := by decide +kernel
    simp [cost,bound,z,umean]
  | @insert i s hi ih =>
    have hd := (repricing .equal).1
    have cross : umean A (fun a => f i a * ∑ j ∈ s, f j a) ≤ mu f i * ∑ j ∈ s, mu f j := by
      simp only [mul_sum,umean_sum]
      apply sum_le_sum
      intro j hj
      exact joint i j (by rintro rfl; contradiction)
    unfold cost
    simp only [sum_insert hi]
    apply (umean_mono fun a => combine (nn i a) (sum_nonneg fun j _ => nn j a)).trans
    rw [umean_add,umean_add]
    simp only [div_eq_mul_inv,umean_mul_right]
    apply (add_le_add (add_le_add le_rfl ih)
      (mul_le_mul_of_nonneg_right cross (by positivity))).trans
    unfold bound
    simp only [sum_insert hi]
    exact le_of_eq (by ring)

theorem clipped (s : Finset I) (f : I → A → ℚ)
    (nn : ∀ i a, 0 ≤ f i a)
    (joint : ∀ i j, i ≠ j → umean A (fun a => f i a * f j a) ≤ mu f i * mu f j) :
    cost s f ≤ min (∑ i ∈ s, mu f i) (bound s f) := by
  apply le_min _ (grouped s f nn joint)
  unfold mu
  rw [←umean_sum]
  apply umean_mono
  intro a
  have z : price 0 = 0 := by decide +kernel
  simpa only [zero_add,z] using Flex.fullIncrement (x:=0) (sum_nonneg (s:=s) fun i _ => nn i a)
#print axioms clipped
end
end Short2755.Primary.RootBudget
