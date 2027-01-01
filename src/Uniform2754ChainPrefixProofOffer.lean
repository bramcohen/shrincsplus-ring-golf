import Uniform2754ChainPrefixProofPooledCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def offer (k : Fin 3) (i : Fin 28) :=
  let v : List ℕ := match k.val with
    | 0 => [0, 0, 42, 665, 5856, 31209, 119996, 419915, 1142744, 2870000, 6253033, 11891385, 19926621, 30389462, 41802244, 52515172, 60476113, 64353238, 63455764, 59435025, 51813236, 42212898, 33891901, 24981943, 17694629, 12045134, 8250372, 5227068]
    | 1 => [0, 0, 14, 73, 688, 4131, 17889, 55957, 162065, 385715, 893191, 1635407, 2954989, 4764707, 7124830, 9629064, 11970694, 13830525, 15116224, 15266696, 14402899, 12919299, 11223530, 8986356, 7304877, 5376459, 3878857, 2680113]
    | 2 => [0, 0, 13, 13, 25, 94, 396, 1366, 3535, 8949, 19988, 38232, 67007, 103024, 148982, 196210, 240366, 275927, 295389, 295239, 288617, 269417, 229783, 197223, 154022, 115289, 86039, 61006]
    | _ => []
  v[i.val]?.getD 0

theorem sumOffer :
    (∑ k, ∑ i, offer k i) = 764887065 := by decide +kernel

theorem within (h : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
    (∑ p, charge k i p) ≤ offer k i) :
    Edge.late * 10^6 ≤ batchedTargets.late :=
  fit offer (by rw [sumOffer];decide) h

#print axioms within
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
