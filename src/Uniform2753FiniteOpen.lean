import Uniform2753OpenJoin
import Uniform2754ChainPrefixProofOpenScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

/-- Aggregate across cells before testing the 29 degrees, allowing different
    cells to have their largest weighted moment at different degrees. -/
theorem finiteOpen (j g : ℕ) (M : PooledRows.Cell → ℕ → ℚ)
    (cover : ∀ c ∈ PooledRows.eligible g, MomentCover c j g (M c))
    (E : ℕ → ℚ) (top : ∀ t ≤ 28, (∑ c ∈ PooledRows.eligible g,
      openWeight j c * confined (c.2.val+1) (M c) t) ≤ E t)
    {C : ℚ} (nn : 0 ≤ C)
    (price : ∀ d ≤ 28, gapShifted g d (confined 28 E) * 134^d ≤ C) :
    Covered j g C := by
  refine ⟨nn,M,cover,fun d => ?_⟩
  have ub : gapShifted g d (confined 28 E) * 134^d ≤ C := by
    by_cases hd : d ≤ 28
    · exact price d hd
    rw [gapShiftOff _ _ _ _ (by omega),zero_mul]
    exact nn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ub
  unfold gapShifted Tilt.binomial
  refine div_le_div_of_nonneg_right (sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)) (by positivity)
  dsimp only
  by_cases h : d+r ≤ 28
  · rw [show confined 28 E (d+r) = E (d+r) from if_pos h]
    exact top _ h
  rw [show confined 28 E (d+r) = 0 from if_neg h]
  apply le_of_eq
  apply sum_eq_zero
  intro c _
  have hx : ¬ d+r ≤ c.2.val+1 := by omega
  rw [show confined (c.2.val+1) (M c) (d+r) = 0 from if_neg hx,mul_zero]
#print axioms finiteOpen
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
