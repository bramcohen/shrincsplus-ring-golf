import Uniform2754IncompletePrefixScalarArea
import Uniform2754IncompletePrefixBonusCap
import Uniform2754IncompletePrefixFollow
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
namespace Stem.Layout
variable {h : ℕ}

def areaCeiling (d : ↥(catalog j k L q)) (v : Tilt q (j.val+1) h L)
    (R : Roots) (r : ℕ) (p x : ℚ) :=
  (1/2:ℚ)^(plan d).pattern.bits * (v.scale : ℚ) * p^(plain d).old.length *
    (Extra.base p (v.marked R r x) (slotsHere L h) *
      Extra.bumps p (v.marked R r x) (SheetMass.slotRate d.val.start) (slotsHere L h)
        ((plain d).old.map (lastSpot d)))

theorem areaCostLe (d : ↥(catalog j k L q)) (v : Tilt q (j.val+1) h L)
    (R : Roots) (r : ℕ) {p x : ℚ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    areaCost d v R r p x ≤ areaCeiling d v R r p x := by
  have hd (z : Spot) : 0 ≤ v.marked R r x z := by
    refine mul_nonneg (sub_nonneg.mpr (one_le_pow₀ v.positive)) ?_
    unfold labelPrice
    positivity
  have hb : 0 ≤ Extra.base p (v.marked R r x) (slotsHere L h) :=
    prod_nonneg fun z _ => add_nonneg zero_le_one (mul_nonneg hp (hd z))
  unfold areaCost areaCeiling
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (bonusCap hp hd (flatNN d) _ _ (lastSpot d) (flatFollow d)) hb) (by positivity)

#print axioms areaCostLe
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
