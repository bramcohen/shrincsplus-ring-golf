import Uniform2754IncompletePrefixOutlineArea
import Uniform2754IncompletePrefixSideReplay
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

def areaScale (v : Tilt q t h L) (R : Roots) (r : ℕ) (p x : ℚ) :=
  (v.scale : ℚ) * Extra.base p (v.marked R r x) (slotsHere L h)

def areaBonus (v : Tilt q t h L) (R : Roots) (r : ℕ) (p x : ℚ) (y : ℤ) :=
  Extra.bonus p (v.marked R r x) (SheetMass.slotRate y) (slotsHere L h)

theorem areaSigns (v : Tilt q t h L) (R : Roots) (r : ℕ) {p x : ℚ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) :
    0 ≤ areaScale (L:=L) v R r p x ∧ ∀ y z, 1 ≤ areaBonus (L:=L) v R r p x y z := by
  have hd (z : Spot) : 0 ≤ v.marked R r x z := by
    refine mul_nonneg (sub_nonneg.mpr (one_le_pow₀ v.positive)) ?_
    unfold labelPrice
    positivity
  have pos (z) := add_nonneg zero_le_one (mul_nonneg hp (hd z))
  refine ⟨mul_nonneg v.scale.property (prod_nonneg fun z _ => pos z),?_⟩
  intro y z
  exact le_add_of_nonneg_right (sum_nonneg fun a _ =>
    div_nonneg (mul_nonneg (followNN ..) (hd a)) (pos a))

theorem areaFactor (v : Tilt q t h L) (R : Roots) (r : ℕ) (p x : ℚ) (o : Outline) :
    areaRate (L:=L) v R r p x o = areaScale (L:=L) v R r p x *
      ((1/2:ℚ)^o.pattern.bits * p^o.pattern.degree *
        trailCost (areaBonus (L:=L) v R r p x o.start) (finalSpots o)) := by
  have eq (l : List Spot) :
      Extra.bumps p (v.marked R r x) (SheetMass.slotRate o.start) (slotsHere L h) l =
        trailCost (areaBonus (L:=L) v R r p x o.start) l := by
    induction l with
    | nil => rfl
    | cons z l ih =>
      rw [Extra.bumps,ih]
      rfl
  rw [areaRate,eq,areaScale]
  ring

#print axioms areaSigns
#print axioms areaFactor
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
