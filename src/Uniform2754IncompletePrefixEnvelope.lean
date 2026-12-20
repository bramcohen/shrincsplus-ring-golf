import Uniform2754IncompletePrefixExtract
import Uniform2754IncompletePrefixSum
import Uniform2754HighSourceOrbitFirstEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Tilt
variable {h : ℕ} {g : ℤ} {Y : Type}

def marked (v : Tilt q t h g) (R : Roots) (r : ℕ) (x : ℚ) (z : Spot) :=
  OrbitLimits.delta v.base g h z * (1+x*labelPrice R r z.1)

theorem envelope (v : Tilt q t h g) (R : Roots) (r : ℕ) {x a C : ℚ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ C) {rate : Y → Spot → ℚ}
    (nn : ∀ y z, 0 ≤ rate y z) (ys : List Y) (p : Fin q → Spot → ℚ)
    (cap : ∀ s ⊆ slotsHere g h, columns p s ≤ C * Extra.roll a rate ys s) :
    x^r * v.bill R p r ≤
      (v.scale : ℚ) * C * (Extra.base a (v.marked R r x) (slotsHere g h) *
        Extra.bumps a (v.marked R r x) rate (slotsHere g h) ys) := by
  have nnD (z : Spot) : 0 ≤ v.marked R r x z := by
    refine mul_nonneg (sub_nonneg.mpr (one_le_pow₀ v.positive)) ?_
    unfold labelPrice
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Extra.envelope ha nnD nn ys _)
    (mul_nonneg v.scale.property hc))
  rw [bill,Extra.total,mul_sum,mul_sum]
  refine sum_le_sum fun s hs => ?_
  have mk : 0 ≤ spotMarks R s r := by
    unfold spotMarks
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by unfold labelPrice; positivity
  have lim := mul_le_mul (cap s (mem_powerset.mp hs)) (Forest.extractMarks R s r hx)
    (mul_nonneg (pow_nonneg hx _) mk) (mul_nonneg hc (Extra.rollNN ha nn ys _))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left lim (show 0 ≤ (v.pay s : ℚ) by positivity)).trans ?_)
  · exact le_of_eq (by ring)
  simp only [marked,prod_mul_distrib]
  change (v.scale : ℚ) * OrbitLimits.factor v.base g h s * _ ≤ _
  unfold OrbitLimits.factor
  exact le_of_eq (by ring)

#print axioms envelope
end Stem.Tilt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
