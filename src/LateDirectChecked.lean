import LateDirectBankVerified
import LateDirectLoadRead
import LateDirectReady7
import LateDirectReady8
import LateDirectReady9
import LateDirectReady10
import LateDirectReady11
import LateDirectReady12
import LateDirectReady13
import LateDirectReady14
import LateDirectReady15
import LateDirectReady16
import LateDirectReady17
import LateDirectReady18
import LateDirectReady19
import LateDirectReady20
import LateDirectReady21
import LateDirectReady22
import LateDirectReady23
import LateDirectReady24
import LateDirectReady25
import LateDirectReady26
import LateDirectReady27
import LateDirectReady28

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast.Bank.Run.Shared
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

theorem loads (k : Fin 3) (i : Fin 28) (hi : 7 ≤ i.val+1) :
    Load (i.val+1) (Event.width k) (numerator k i) := by
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · fin_cases k
    · exact N7.load16
    · exact N7.load32
    · exact N7.load64
  · fin_cases k
    · exact N8.load16
    · exact N8.load32
    · exact N8.load64
  · fin_cases k
    · exact N9.load16
    · exact N9.load32
    · exact N9.load64
  · fin_cases k
    · exact N10.load16
    · exact N10.load32
    · exact N10.load64
  · fin_cases k
    · exact N11.load16
    · exact N11.load32
    · exact N11.load64
  · fin_cases k
    · exact N12.load16
    · exact N12.load32
    · exact N12.load64
  · fin_cases k
    · exact N13.load16
    · exact N13.load32
    · exact N13.load64
  · fin_cases k
    · exact N14.load16
    · exact N14.load32
    · exact N14.load64
  · fin_cases k
    · exact N15.load16
    · exact N15.load32
    · exact N15.load64
  · fin_cases k
    · exact N16.load16
    · exact N16.load32
    · exact N16.load64
  · fin_cases k
    · exact N17.load16
    · exact N17.load32
    · exact N17.load64
  · fin_cases k
    · exact N18.load16
    · exact N18.load32
    · exact N18.load64
  · fin_cases k
    · exact N19.load16
    · exact N19.load32
    · exact N19.load64
  · fin_cases k
    · exact N20.load16
    · exact N20.load32
    · exact N20.load64
  · fin_cases k
    · exact N21.load16
    · exact N21.load32
    · exact N21.load64
  · fin_cases k
    · exact N22.load16
    · exact N22.load32
    · exact N22.load64
  · fin_cases k
    · exact N23.load16
    · exact N23.load32
    · exact N23.load64
  · fin_cases k
    · exact N24.load16
    · exact N24.load32
    · exact N24.load64
  · fin_cases k
    · exact N25.load16
    · exact N25.load32
    · exact N25.load64
  · fin_cases k
    · exact N26.load16
    · exact N26.load32
    · exact N26.load64
  · fin_cases k
    · exact N27.load16
    · exact N27.load32
    · exact N27.load64
  · fin_cases k
    · exact N28.load16
    · exact N28.load32
    · exact N28.load64

theorem verified (k : Fin 3) (i : Fin 28) (hi : 7 ≤ i.val+1) :
    acrossDates direct k i ≤ directFee k i (numerator k i) :=
  from_loads tables_ok loads k i hi

theorem weighted (lo : ∀ k (i : Fin 28), 3 ≤ i.val+1 → i.val+1 ≤ 6 →
    (∑ p, PooledRows.charge k i p) ≤ (directTicks k i : ℚ)) :
    pooled direct ≤ 723609753 := weightedDirect lo verified

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Six
