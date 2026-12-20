import Uniform2754IncompletePrefixUnitTotal
import Uniform2754IncompletePrefixScalarTotal
import Uniform2754IncompletePrefixAreaFactor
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

theorem scalarSide (m q L h c : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    {p : ℚ} (hp : 0 < p) :
    ∑ o ∈ reduced m q L, scalarCost L h c b p o ≤
      unitTotal m q L p (scalarBonus L h c b p) := by
  refine (unitBound m q L _ (c:=1) zero_le_one hp.le _ (scalarBonusOne L h c nn hp.le)
    ?_).trans (one_mul _).le
  intro o
  rw [scalarFactor L h c b hp,one_mul]

theorem areaSide (m : ℕ) (v : Tilt q t h L) (R : Roots) (r : ℕ) {p x : ℚ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) :
    ∑ o ∈ reduced m q L, areaRate (L:=L) v R r p x o ≤
      areaScale (L:=L) v R r p x * unitTotal m q L p (areaBonus (L:=L) v R r p x) := by
  obtain ⟨hc,hf⟩ := areaSigns (L:=L) v R r hp hx
  exact unitBound m q L _ hc hp _ hf fun o => (areaFactor (L:=L) v R r p x o).le

#print axioms scalarSide
#print axioms areaSide
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
