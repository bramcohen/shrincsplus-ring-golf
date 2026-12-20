import Uniform2754IncompletePrefixEnvelope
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

theorem weightedEnvelope (v : Tilt q t h g) (R : Roots) (r : ℕ) {x a C w : ℚ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ C) (hw : 0 ≤ w) {rate : Y → Spot → ℚ}
    (nn : ∀ y z, 0 ≤ rate y z) (ys : List Y) (p : Fin q → Spot → ℚ)
    (cap : ∀ s ⊆ slotsHere g h, w * columns p s ≤ C * Extra.roll a rate ys s) :
    w * (x^r * v.bill R p r) ≤
      (v.scale : ℚ) * C * (Extra.base a (v.marked R r x) (slotsHere g h) *
        Extra.bumps a (v.marked R r x) rate (slotsHere g h) ys) := by
  rcases hw.eq_or_lt with eq|pos
  · rw [←eq,zero_mul]
    have hd (z : Spot) : 0 ≤ v.marked R r x z := by
      refine mul_nonneg (sub_nonneg.mpr (one_le_pow₀ v.positive)) ?_
      unfold labelPrice
      positivity
    exact mul_nonneg (mul_nonneg v.scale.property hc) (mul_nonneg
      (prod_nonneg fun z _ => add_nonneg zero_le_one (mul_nonneg ha (hd z)))
      (Extra.boosts ha hd nn (Subset.refl _) ys).1)
  have lim := v.envelope R r hx ha (div_nonneg hc pos.le) nn ys p (by
    intro s hs
    rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm (columns p s)]
    exact cap s hs)
  refine (mul_le_mul_of_nonneg_left lim pos.le).trans (le_of_eq ?_)
  field_simp

#print axioms weightedEnvelope
end Stem.Tilt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
