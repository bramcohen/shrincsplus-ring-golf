import Uniform2754ChainPrefixProofPooledPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch
open scoped Classical
noncomputable section
namespace PooledRows

def detailedOffer (k : Fin 3) (i : Fin 28) :=
  let v : List ℕ := match k.val with
    | 0 => [0, 0, 90, 3002, 5804, 11124, 46330, 198456, 676820, 1903757, 4502867, 9129524, 16142033, 25024489, 35012332, 44223126, 50850060, 53617865, 52164293, 47627388, 40203369, 31766303, 23645522, 16630377, 11133885, 7625954, 4762719, 4201849]
    | 1 => [0, 0, 18, 264, 3426, 23810, 63642, 126329, 117036, 237989, 548770, 1126533, 1905349, 3091369, 4710086, 6501161, 8190612, 9489919, 10156175, 10110101, 9398202, 8198939, 6759272, 5638048, 4239063, 3625802, 3167310, 2932647]
    | 2 => [0, 0, 13, 18, 74, 467, 2174, 7507, 21458, 54071, 113393, 216431, 350814, 519355, 748102, 1000567, 1227354, 1402965, 1492586, 1503971, 1579448, 1416461, 1217047, 1038340, 809858, 610221, 437952, 318383]
    | _ => []
  v[i.val]?.getD 0

theorem totalDetailed : (∑ k, ∑ i, detailedOffer k i) = 597560240 := by decide +kernel

theorem actualUpper (q : Fin 3 → Fin 28 → ℕ)
    (rows : ∀ k (i : Fin 28), 3 ≤ i.val+1 → (∑ p, charge k i p) ≤ q k i) :
    Edge.late * 10^6 ≤ ((∑ k, ∑ i, q k i : ℕ) : ℚ) / 2^20 := by
  rw [le_div_iff₀ (by norm_num : (0:ℚ) < 2^20),combined]
  simp only [Nat.cast_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
  by_cases hi : 3 ≤ i.val+1
  · exact rows k i hi
  have e (p : Fin 44) : charge k i p = 0 := by
    unfold charge;split
    · exact small _ (by assumption) _ _ (by omega)
    rfl
  simp [e]

open Ordered.Census

theorem detailedUpper (bits : ℕ) (C : Fin 3 → Fin 28 → Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Switches)
    (rows : ∀ k (i : Fin 28), 3 ≤ i.val+1 →
      combinedCharge bits k i (C k i) + ∑ p ∈ activeDates, Ordered.Census.residual k i p ≤ detailedOffer k i) :
    Edge.late * 10^6 ≤ 597560240 / 2^20 := by
  have h := actualUpper detailedOffer (fun k i hi =>
    (combinedCost bits k i (C k i)).trans (rows k i hi))
  rw [totalDetailed] at h
  exact_mod_cast h
#print axioms detailedUpper
end PooledRows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
