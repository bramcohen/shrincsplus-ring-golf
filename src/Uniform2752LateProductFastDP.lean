import Uniform2752LateProductFastDPProof
import Uniform2752LateProductFastDPCheck

/-! Drop-in replacement for `Uniform2754ChainLateProofDpIncompleteClosed`:
proves `pooled incomplete ≤ 384789314` from `fastDP_132_ok` with ZERO imports of
`Uniform2754LateProductCosts`, `Last7..28`, `LastAll`, `RowsN7..28`,
`LateProductRows`, `RateWords`, or `RateFixed*`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
set_option autoImplicit false
open Finset PooledRows Ordered.Census
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass
open scoped Classical
noncomputable section

theorem weightedIncompleteFastDP : pooled incomplete ≤ (384789314 : ℚ) :=
  weightedIncomplete_of_root
    (_root_.Uniform2754.LateProduct.FastDP.rootBound_of_checkAllTriples132
      _root_.Uniform2754.LateProduct.FastDP.fastDP_132_ok)

#print axioms weightedIncompleteFastDP

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
