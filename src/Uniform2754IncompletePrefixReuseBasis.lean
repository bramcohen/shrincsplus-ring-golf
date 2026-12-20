import Uniform2754IncompletePrefixLeafBasis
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
namespace Stem

theorem reuseBasis (M : ℕ → ℚ≥0) (q c d : ℕ) (B : Spot → ℚ) (ys : List Spot) (r : ℕ) :
    SheetMass.reuse B (Stopped.leaf M q c d) ys r =
      ∑ e ∈ range (q+1-c), SheetMass.reuse B (degreeBasis c d e) ys r * (M (e+c) : ℚ) := by
  induction ys generalizing r with
  | nil => simpa only [SheetMass.reuse] using leafBasis M q c d r
  | cons y ys ih =>
    rw [SheetMass.reuse,ih,ih,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [SheetMass.reuse,add_mul,mul_assoc]

#print axioms reuseBasis
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
