import Uniform2754IncompletePrefixFinalSpots
import Uniform2754IncompletePrefixAreaCeiling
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

def areaRate (v : Tilt q t h L) (R : Roots) (r : ℕ) (p x : ℚ) (o : Outline) :=
  (1/2:ℚ)^o.pattern.bits * (v.scale : ℚ) * p^o.pattern.degree *
    (Extra.base p (v.marked R r x) (slotsHere L h) *
      Extra.bumps p (v.marked R r x) (SheetMass.slotRate o.start) (slotsHere L h) (finalSpots o))

theorem fromArea (d : ↥(catalog j k L q)) (v : Tilt q (j.val+1) h L)
    (R : Roots) (r : ℕ) {p x : ℚ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    areaCost d v R r p x ≤ areaRate (L:=L) v R r p x (outline (plan d)) := by
  refine (areaCostLe d v R r hp hx).trans (le_of_eq ?_)
  have degree : (plain d).old.length = (plan d).pattern.degree :=
    (nameLength (plain d).marks).symm
  rw [areaCeiling,areaRate,finalSpotsEq,degree]
  rfl

theorem areaRateNN (v : Tilt q t h L) (R : Roots) (r : ℕ)
    {p x : ℚ} (hp : 0 ≤ p) (hx : 0 ≤ x) (o : Outline) :
    0 ≤ areaRate (L:=L) v R r p x o := by
  have hd (z : Spot) : 0 ≤ v.marked R r x z := by
    refine mul_nonneg (sub_nonneg.mpr (one_le_pow₀ v.positive)) ?_
    unfold labelPrice
    positivity
  have hb : 0 ≤ Extra.base p (v.marked R r x) (slotsHere L h) :=
    prod_nonneg fun z _ => add_nonneg zero_le_one (mul_nonneg hp (hd z))
  have nn (a z : Spot) : 0 ≤ SheetMass.slotRate o.start a z := followNN ..
  unfold areaRate
  exact mul_nonneg (by positivity) (mul_nonneg hb (Extra.boosts hp hd nn (Subset.refl _) _).1)

#print axioms fromArea
#print axioms areaRateNN
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
