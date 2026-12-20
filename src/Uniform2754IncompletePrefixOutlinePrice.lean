import Uniform2754IncompletePrefixFinalSpots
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
variable {h : ℕ} {s : Finset Spot}

def scalarCost (L h c : ℕ) (b : ℕ → Spot → ℚ) (p : ℚ) (o : Outline) :=
  (1/2:ℚ)^o.pattern.bits *
    ((finalSpots o).map fun u => p + Grouped.ceiling (shapeOf o L h) b c u).prod

def degreeCost (L h c : ℕ) (b : ℕ → Spot → ℚ) (o : Outline) (e : ℕ) :=
  (1/2:ℚ)^o.pattern.bits * SheetMass.reuse (Grouped.ceiling (shapeOf o L h) b c)
    (degreeBasis c o.pattern.degree e) (finalSpots o) c

theorem fromScalar (d : ↥(catalog j k L q)) (sub : s ⊆ slotsHere L h)
    (b : ℕ → Spot → ℚ) (nn : ∀ c z, 0 ≤ b c z) (p a : ℚ)
    (cap : scalarCost L h s.card b p (outline (plan d)) ≤ a) : ScalarPrice d s p a := by
  rw [scalarCost,finalSpotsEq,shapeOfEq] at cap
  exact scalarCeiling d sub b nn p a cap

theorem fromDegree (d : ↥(catalog j k L q)) (sub : s ⊆ slotsHere L h)
    (b : ℕ → Spot → ℚ) (nn : ∀ c z, 0 ≤ b c z) (w : ℕ → ℚ)
    (cap : ∀ e ∈ range (q+1-s.card), degreeCost L h s.card b (outline (plan d)) e ≤ w e) :
    DegreePrice d s w := by
  refine degreeCeiling d sub b nn w fun e he => ?_
  have lim := cap e he
  rw [degreeCost,shapeOfEq,finalSpotsEq] at lim
  exact lim

#print axioms fromScalar
#print axioms fromDegree
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
