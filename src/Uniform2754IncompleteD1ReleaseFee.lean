import Uniform2754IncompletePrefixRateCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

open Layout

/-- A fee paid for a released label covers its influence in every selected subset. -/
theorem releaseBound {q : ℕ} (r base fee : Fin q → ℚ)
    (nn : ∀ i, 0 ≤ r i) (pos : ∀ i, 0 ≤ base i)
    (large : ∀ i, 1 ≤ fee i) (le : ∀ i, r i ≤ fee i * base i) (d : ℕ) :
    orderedCost univ r d ≤ (∏ i, fee i) * orderedCost univ base d := by
  rw [orderedCost,orderedCost,mul_left_comm (∏ i, fee i)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold subsetCost
  rw [mul_sum]
  apply sum_le_sum
  intro T _
  have h : ∏ i ∈ T, r i ≤ ∏ i ∈ T, fee i * base i :=
    prod_le_prod (fun i _ => nn i) (fun i _ => le i)
  rw [prod_mul_distrib] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg (fun i _ => pos i)))
  exact prod_le_prod_of_subset_of_one_le (subset_univ T)
    (fun i _ => zero_le_one.trans (large i)) (fun i _ _ => large i)

theorem releasedProfile {q : ℕ} (r base fee : Fin q → ℚ)
    (nn : ∀ i, 0 ≤ r i) (tier : ∀ i, base i = 1 ∨ base i = 2 ∨ base i = 4 ∨ base i = 8)
    (large : ∀ i, 1 ≤ fee i) (le : ∀ i, r i ≤ fee i * base i) (d : ℕ) :
    orderedCost univ r d ≤ (∏ i, fee i) * (Layout.counts univ base).vector d := by
  rw [←vectorEq _ tier]
  refine releaseBound _ _ _ nn ?_ large le d
  intro i
  rcases tier i with e|e|e|e <;> rw [e] <;> norm_num

#print axioms releasedProfile
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
