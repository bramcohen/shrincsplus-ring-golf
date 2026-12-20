import Uniform2754IncompletePrefixSideRates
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

def spotBonus (U : ℤ → Spot → Spot → ℚ) (v : Tilt q t h L) (R : Roots)
    (r : ℕ) (p x : ℚ) (y : ℤ) :=
  Extra.bonus p (v.marked R r x) (U y) (slotsHere L h)

def weightedArea (v : Tilt q t h L) (R : Roots) (r : ℕ) (p x : ℚ)
    (F : ℤ → Spot → ℚ) (o : Outline) :=
  areaScale (L:=L) v R r p x *
    ((1/2:ℚ)^o.pattern.bits * p^o.pattern.degree * trailCost (F o.start) (finalSpots o))

theorem spotOne {U : ℤ → Spot → Spot → ℚ} (nn : ∀ y u z, 0 ≤ U y u z)
    (v : Tilt q t h L) (R : Roots) (r : ℕ) {p x : ℚ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (y : ℤ) (u : Spot) :
    1 ≤ spotBonus (L:=L) U v R r p x y u := by
  refine le_add_of_nonneg_right (sum_nonneg fun z _ => ?_)
  have hd : 0 ≤ v.marked R r x z := by
    refine mul_nonneg (sub_nonneg.mpr (one_le_pow₀ v.positive)) ?_
    unfold labelPrice
    positivity
  exact div_nonneg (mul_nonneg (nn y u z) hd) (add_nonneg zero_le_one (mul_nonneg hp hd))

theorem weightedCap (d : ↥(catalog j k L q)) {U : ℤ → Spot → Spot → ℚ}
    (cap : ∀ i ∈ (plain d).old, ∀ z, flat d i z ≤ U d.val.start (lastSpot d i) z)
    (v : Tilt q (j.val+1) h L) (R : Roots) (r : ℕ) {p x : ℚ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) :
    areaCost d v R r p x ≤ weightedArea (L:=L) v R r p x
      (spotBonus (L:=L) U v R r p x) (outline (plan d)) := by
  have hd (z : Spot) : 0 ≤ v.marked R r x z := by
    refine mul_nonneg (sub_nonneg.mpr (one_le_pow₀ v.positive)) ?_
    unfold labelPrice
    positivity
  have hb : 0 ≤ Extra.base p (v.marked R r x) (slotsHere L h) :=
    prod_nonneg fun z _ => add_nonneg zero_le_one (mul_nonneg hp (hd z))
  have eq (l : List Spot) :
      Extra.bumps p (v.marked R r x) (U d.val.start) (slotsHere L h) l =
        trailCost (spotBonus (L:=L) U v R r p x d.val.start) l := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [Extra.bumps,ih]
      rfl
  have degree : (plain d).old.length = (plan d).pattern.degree :=
    (nameLength (plain d).marks).symm
  unfold areaCost
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (bonusCap hp hd (flatNN d) _ _ (lastSpot d) cap) hb) (by positivity)).trans (le_of_eq ?_)
  rw [weightedArea,areaScale,finalSpotsEq,degree,eq]
  unfold outline
  dsimp only
  rw [show (plan d).start = d.val.start from rfl]
  ring

#print axioms weightedCap
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
