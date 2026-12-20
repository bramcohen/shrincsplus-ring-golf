import Uniform2754IncompletePrefixOutlinePrice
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

def scalarBonus (L h c : ℕ) (b : ℕ → Spot → ℚ) (p : ℚ) (y : ℤ) (z : Spot) :=
  1 + Grouped.ceiling ⟨h,L,y,[]⟩ b c z / p

theorem scalarBonusOne (L h c : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    {p : ℚ} (hp : 0 ≤ p) (y : ℤ) (z : Spot) : 1 ≤ scalarBonus L h c b p y z :=
  le_add_of_nonneg_right (div_nonneg (Grouped.ceilingNN _ nn _ _) hp)

theorem scalarFactor (L h c : ℕ) (b : ℕ → Spot → ℚ) {p : ℚ} (hp : 0 < p) (o : Outline) :
    scalarCost L h c b p o = (1/2:ℚ)^o.pattern.bits * p^o.pattern.degree *
      trailCost (scalarBonus L h c b p o.start) (finalSpots o) := by
  let B := Grouped.ceiling (shapeOf o L h) b c
  have eq (l : List Spot) : (l.map fun z => p + B z).prod =
      p^l.length * trailCost (scalarBonus L h c b p o.start) l := by
    induction l with
    | nil => simp [trailCost]
    | cons z l ih =>
      have e : p + B z = p * scalarBonus L h c b p o.start z := by
        change p + B z = p * (1 + B z / p)
        rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
      rw [List.map_cons,List.prod_cons,ih,e,List.length_cons,pow_succ]
      simp only [trailCost,List.map_cons,List.prod_cons]
      ring
  have len : (finalSpots o).length = o.pattern.degree := by simp [finalSpots]
  rw [scalarCost,mul_assoc,←len]
  exact congrArg ((1/2:ℚ)^o.pattern.bits * ·) (eq _)

#print axioms scalarFactor
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
