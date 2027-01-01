import SignLogCapMomentFlow2752

/-! Sum the scan inequalities over the live payment classes on a single
    table and retain the already terminal paths. See LogCapMoment2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf Alias29.Contest
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {X : Type} [Fintype X] (p : Sheet) (t : Trace X)

def restricted (i : ℕ) (j : Option Level) (f : X → ℝ) : ℝ :=
  𝔼 x, if t.live i x = j then f x else 0

theorem split_live (i : ℕ) (f : X → ℝ) :
    (𝔼 x, f x) = restricted t i none f + ∑ j : Level, restricted t i (some j) f := by
  unfold restricted
  rw [← Finset.expect_sum_comm, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases t.live i x <;> simp

theorem restricted_after (i : ℕ) (j : Level) :
    restricted t i (some j) (quote p t (i+1)) =
      part p t i j .skip + part p t i j .shared + part p t i j .fresh := by
  unfold restricted part
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro x _
  cases t.kind i x <;> simp

theorem restricted_before (i : ℕ) (j : Level) :
    restricted t i (some j) (quote p t i) = weight t i j * p.value j := by
  unfold restricted weight
  rw [Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro x _
  by_cases e : t.live i x = some j <;> simp [e, quote]

theorem one_scan (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    {i : ℕ} (hi : i < 2^25) :
    (𝔼 x, quote p t (i+1) x) ≤ 𝔼 x, quote p t i x := by
  rw [split_live t i (quote p t (i+1)), split_live t i (quote p t i)]
  apply add_le_add
  · unfold restricted
    apply Finset.expect_le_expect
    intro x _
    split
    · exact laws.frozen i hi x ‹_›
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro j _
    rw [restricted_after,restricted_before]
    exact live_bound p t laws replay owner hi j

theorem scans (laws : StageLaws p t) (replay : Replay p t) (owner : OwnerCost p t)
    (i : ℕ) (hi : i ≤ 2^25) :
    (𝔼 x, quote p t i x) ≤ 𝔼 x, quote p t 0 x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    exact (one_scan p t laws replay owner (i := i) hi).trans (ih (by omega))

#print axioms split_live
#print axioms restricted_after
#print axioms restricted_before
#print axioms one_scan
#print axioms scans
end
end Alias29.U2752.LogCap.Price
