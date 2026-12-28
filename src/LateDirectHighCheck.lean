import LateDirectHigh
import LateDirectBankVerified

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat

theorem high_of_openings {N : Fin 3 → Fin 28 → ℕ}
    (tests : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      Numeric.Lookup.test Numeric.Lookup.tables directPrices (Event.width k) (i.val+1) (N k i) = true)
    (k : Fin 3) (i : Fin 28) (hi : 7 ≤ i.val+1) :
    acrossDates direct k i ≤ directFee k i (N k i) :=
  direct_high (Numeric.Lookup.tables_verified directPrices tests).1 k i hi

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
