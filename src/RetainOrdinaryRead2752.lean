import RetainOrdinaryGate2752
import RetainTransitionProof2752
import Uniform2754ChainRadiusProofJointShiftArrPoly

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

namespace Sweep
open Polynomial Paired.Duty.RefinedGate
open RetainPacked2752.OrdinaryGate (Weights openings combined combined_eq)

private theorem arrival_mass (x : RetainPacked2752.State) (u d q R : ℕ) :
    (arrivalPoly (restore x) u d q).eval R =
      RetainPacked2752.blockMass x u d q R (R^(q+1)) := by
  rw [arrivalEval, ← packedMass]
  rfl

private theorem arrival_incoming (x : RetainPacked2752.State) (u d q r : ℕ) :
    (arrivalPoly (restore x) u d q).coeff r = RetainPacked2752.incoming u d q x r := by
  rw [← arrivalRead]
  exact (congrFun (packedIncoming u d q (restore x)) r).symm

theorem ordinary_read (v : RetainPacked2752.State) (w : Weights) (u d q R r : ℕ)
    (h : combined v w u d q 1 1 < R) :
    _root_.Alias29.Radix.unpack R (combined v w u d q R (R^(q+1))) r =
      ∑ z ∈ range (openings v q + 1), ∑ t ∈ range (if z = 0 then 1 else 4),
        w z t * RetainPacked2752.incoming u d q {v with z := z, tz := t} r := by
  let p : Polynomial ℕ :=
    ∑ z ∈ range (openings v q + 1), ∑ t ∈ range (if z = 0 then 1 else 4),
      Polynomial.C (w z t) * arrivalPoly (restore {v with z := z, tz := t}) u d q
  have ev (x : ℕ) : p.eval x = combined v w u d q x (x^(q+1)) := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, arrival_mass, combined_eq]
  have bound : p.eval 1 < R := by rw [ev, one_pow]; exact h
  rw [← ev R, readEval _ _ _ bound]
  simp only [p, finsetSum_coeff, coeff_C_mul, arrival_incoming]

end Sweep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
