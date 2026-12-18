import Uniform2753ScalarCost
import Uniform2753LatePool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset Contacts Batch Paths
open Reentry.Paired.Forest.Single.Prefix
open Mixed
noncomputable section
set_option maxRecDepth 40000
set_option exponentiation.threshold 500000
set_option maxHeartbeats 20000000
open Late.PooledRows
def jointOffer (k : Fin 3) (i : Fin 28) : ℕ :=
  if i.val+1 < 7 then tailOffer k i else
  let xs : List ℕ := match k.val with
    | 0 => [0, 0, 0, 0, 0, 0, 311686, 695710, 1416008, 2918845, 5773974, 10814125, 18084515, 27239368, 37533285, 47142522, 54071681, 57022356, 55665758, 59170408, 50602059, 40636428, 30910887, 22357943, 15499263, 10950258, 7310236, 5957379]
    | 1 => [0, 0, 0, 0, 0, 0, 76422, 151366, 166060, 314755, 651285, 1276890, 2104715, 3343839, 5022510, 6897818, 8669546, 10047038, 10785576, 12481187, 11745920, 10399023, 8739707, 7317957, 5644236, 4767616, 4070343, 3629283]
    | 2 => [0, 0, 0, 0, 0, 0, 2233, 7695, 21742, 55135, 115770, 219531, 354265, 525327, 754711, 1008497, 1235780, 1411998, 1502378, 1524063, 1597073, 1434526, 1232782, 1050927, 821214, 619172, 445782, 322252]
    | _ => []
  xs[i.val]?.getD 0
theorem jointTotal : (∑ k, ∑ i, jointOffer k i) = 712985224 := by decide +kernel
theorem jointLimit (rows : ∀ k (i : Fin 28), 7 ≤ i.val+1 → AtPrice jointOffer k i)
    (pool : (∑ k, ∑ i, sparePart k i) ≤ 157224060) :
    Edge.late * 10^6 ≤ quote2753.late := by
  refine pricedLate _ jointOffer _ (fun k i h => by simp [jointOffer,h]) jointTotal rows ?_
  exact pool.trans (by change (157224060:ℚ) ≤ 870209284 / 2^20 * 2^20 - 712985224; norm_num)
#print axioms jointLimit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
