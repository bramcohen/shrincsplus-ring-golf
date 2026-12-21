import Uniform2754IncompleteD1ByCount
import Uniform2754IncompleteSideDigits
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

open _root_.Uniform2754.SideEval.Wide (digit)
set_option exponentiation.threshold 4096
namespace Bill
variable {t q m : ℕ} (p : Bill t q m) (M : ℕ → ℚ≥0)

theorem areaPremium {A : ℚ≥0} {a : ℕ} (pos : 0 < A)
    (fields : ∀ d ≤ q, M d * A ≤ (digit 352 (q-d) a : ℚ≥0))
    (L u : ℕ) (cap : ∀ d ≤ q, (digit 352 (q-d) a : ℚ≥0) ≤ (u:ℚ≥0) * p.price L ^ d) :
    premium M q 0 (p.price L) * A ≤ u := by
  rw [←le_div_iff₀ pos]
  apply Finset.sup_le
  intro d hd
  have le : d ≤ q := by have := mem_range.mp hd; omega
  rw [add_zero,div_le_iff₀ (pow_pos (p.pos L) d),div_mul_eq_mul_div,le_div_iff₀ pos]
  exact (fields d le).trans (cap d le)

theorem areaFields (W : ℚ≥0) (pos : 0 < W) (a : ℕ)
    (fields : ∀ d ≤ q, M d * (W * 2^192) ≤ (digit 352 (q-d) a : ℚ≥0))
    (u v : ℕ → ℕ)
    (cap : ∀ x < gapLimit q (t+11), p.explicitForest (x+1) ≠ true →
      ∀ d ≤ q, (digit 352 (q-d) a : ℚ≥0) ≤ (u (x+1):ℚ≥0) * p.price (x+1) ^ d)
    (dot : ∀ x < gapLimit q (t+11), p.explicitForest (x+1) ≠ true →
      (p.plan.row M).dot q (p.plan.areaTerm (x+1)) * 2^252 ≤ v (x+1)) :
    p.areaTotal M * W * 2^444 ≤
      ((∑ x ∈ range (gapLimit q (t+11)), u (x+1) * v (x+1) : ℕ) : ℚ≥0) := by
  rw [areaTotal,sum_mul,sum_mul,Nat.cast_sum]
  apply sum_le_sum
  intro x hx
  rw [area]
  split
  · rw [zero_mul,zero_mul]
    exact zero_le
  · rename_i off
    rw [atLength,if_neg off,Nat.cast_mul]
    have h := p.areaPremium M (by positivity) fields (x+1) _ (cap x (mem_range.mp hx) off)
    refine le_trans (le_of_eq ?_) (mul_le_mul h (dot x (mem_range.mp hx) off) zero_le zero_le)
    rw [show (444:ℕ) = 192 + 252 by decide,pow_add]
    ac_rfl

#print axioms areaFields
end Bill
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
