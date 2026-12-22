import Uniform2754ChainRepairPhysicalPool
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Finset Direct Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair

noncomputable section

abbrev PiecePrices := Fin 3 → ℕ → ℕ → Fin 9 → ℚ

structure StartBound (S : Fin 3 → ℕ → ℕ) (p : PiecePrices) : Prop where
  cover : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n →
    ∀ j, j < 26 → ∀ m, piece k n j m ≤ p k n j m
  cost : ∀ k i, i < 98 → Active k (i+1) →
    startBill k (i+1) (p k (i+1)) ≤ (S k (i+1) : ℚ) / 2^20

def joinPrices (p late : PiecePrices) : PiecePrices :=
  fun k n j => if j < 26 then p k n j else late k n j

theorem StartBound.join {S : Fin 3 → ℕ → ℕ} {p : PiecePrices}
    (h : StartBound S p) (late : PiecePrices) : StartBound S (joinPrices p late) := by
  constructor
  · intro k n lo hi a j hj m
    rw [joinPrices, if_pos hj]
    exact h.cover k n lo hi a j hj m
  · intro k i hi a
    refine le_trans ?_ (h.cost k i hi a)
    unfold startBill
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j.val < 26 <;> simp [joinPrices,hj]

#print axioms StartBound.join
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
