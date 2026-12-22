import Uniform2754LateIncompleteSeries
import Uniform2754LateProductRateCertified

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open PooledRows Ordered.Census
open _root_.Uniform2754.LateProduct
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass

theorem weightedIncomplete_of_checks (checked : Fast.FixedMatrices)
    (rows : ∀ {n u c : ℕ}, 7 ≤ n → n ≤ 28 → Width u → c < 2 →
      Fast.RowChecks Fast.words n u c) : pooled incomplete ≤ (384789314 : ℚ) := by
  apply weightedIncomplete_of_series
  intro n u c hu lo hn hc
  exact SeriesChecks.ofRows (A := Fast.words)
    (fun hw hb hk used => Fast.words_of_matrices checked hw hb hk used) (rows lo hn hu hc)

#print axioms weightedIncomplete_of_checks
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
