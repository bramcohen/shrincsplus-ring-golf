import Uniform2754LateWeightedBilling
import Uniform2754LateProjectedReduce

/-! The ledger can take the projected tick table exactly or round it up. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
namespace Billing

theorem projected_fits (P : Fin 44 → Fin 3 → Fin 28 → ℕ)
    (paid : ∀ j k i, Late.Rows.Row j i → Late.needsProjection j i → late j k i (P j k i))
    (B : Late.Rows.Budget)
    (alloc : ∀ j k i, Late.Rows.Row j i → Late.needsProjection j i → P j k i ≤ B.proj j k i) :
    Late.Rows.ProjFits B := by
  intro j k i row
  by_cases np : Late.needsProjection j i
  · exact ((Late.Projected.projectedCensus j k i).trans (paid j k i row np)).trans
      (Nat.cast_le.mpr (alloc j k i row np))
  · rw [Late.projectedZero j k i row.1 np]
    exact Nat.cast_nonneg _

#print axioms projected_fits
end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
