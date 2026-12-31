import Alias29ContactsFirstAll
import Alias29ContactsRange
import Alias29ExternalLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
def actualHeavy : Load.Charges where
  f k n := avg (above k n)
  nn k n := div_nonneg (sum_nonneg (fun a _ => abovePos k n a)) (by positivity)
  low k n hn := by
    change avg (above k n) = 0
    rw [show above k n = fun _ => 0 from funext (fun _ => if_neg (not_lt.mpr hn)),avgConst]
  high k n hn := by
    change avg (above k n) ≤ Load.unitCap k
    rw [show above k n = External.regular k n from funext (fun _ => if_pos (by omega : 28 < n))]
    exact (avgMono (regularCap k n)).trans (avgConst _).le
def largeLaw : Load.HighLaw actualHeavy where
  score := above
  localBound _ _ := le_rfl

theorem assemble {P : Plan} (cert : Certified P) {a d : ℚ}
    (pool : a+d ≤ 22400) (hd : d ≤ 3200)
    (mean : tableCost repairRate + tableCost (quoteFirst P) ≤ 40000/10^6)
    (reg : tableCost repairRate + tableCost (quoteOwners P) + External.reserve ≤ a/10^6)
    (high : actualHeavy.pooledCost + 2/10^16 ≤ d/10^6) :
    External.Ledger actualLaw largeLaw a d where
  pool := pool
  hd := hd
  mean := (tableFirst cert).trans mean
  reg := (add_le_add (tableDirect cert) le_rfl).trans reg
  hc := high
  nx := lowPos
  ny := abovePos
  localPrice k n b := (rangeCover k n b).le

#print axioms assemble
end
end Short2755.Primary.RootGame.Alias29.Reentry

-- rss41003
