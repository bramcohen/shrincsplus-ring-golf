import Uniform2753ThroughSix
import Uniform2754ChainPrefixProofResidualSplit
import Uniform2753Budget
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
open Finset Ordered.Census
open Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel (Switches)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-- Use a single rational residual. No individual ceiling per width or load. -/
def sparePart (k : Fin 3) (i : Fin 28) : ℚ :=
  if 7 ≤ i.val+1 then adjustment k i + missingCost k i else 0

def AtPrice (offer : Fin 3 → Fin 28 → ℕ) (k : Fin 3) (i : Fin 28) : Prop :=
  (∑ p, charge k i p) ≤ (offer k i : ℚ) + ∑ p ∈ activeDates, Ordered.Census.residual k i p

abbrev RowPrice := AtPrice tailOffer

theorem alignedPrice (bits : ℕ) {k : Fin 3} {i : Fin 28} (C : Switches)
    (h : combinedCharge bits k i C ≤ tailOffer k i) : RowPrice k i :=
  (combinedCost bits k i C).trans (add_le_add h le_rfl)

theorem pricedLate (amount : ℚ) (offer : Fin 3 → Fin 28 → ℕ) (ticks : ℕ)
    (fixed : ∀ k (i : Fin 28), i.val+1 < 7 → tailOffer k i = offer k i)
    (cost : (∑ k, ∑ i, offer k i) = ticks)
    (rows : ∀ k (i : Fin 28), 7 ≤ i.val+1 → AtPrice offer k i)
    (pool : (∑ k, ∑ i, sparePart k i) ≤ amount * 2^20 - ticks) :
    Edge.late * 10^6 ≤ amount := by
  suffices e : Edge.late * 10^6 * 2^20 ≤ amount * 2^20 from le_of_mul_le_mul_right e (by norm_num)
  rw [combined]
  have total : (∑ k, ∑ i, (offer k i : ℚ)) = ticks := by exact_mod_cast cost
  refine le_trans (b:=∑ k, ∑ i, ((offer k i : ℚ) + sparePart k i)) ?_ ?_
  · refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
    unfold sparePart
    split
    · rename_i hi
      have e := rows k i hi
      unfold AtPrice at e
      rw [splitResidual] at e
      exact e
    · rename_i hi
      rw [add_zero, ← fixed k i (by omega)]
      by_cases h : 3 ≤ i.val+1
      · by_cases hz : initial k i
        · exact earlyPrice hz
        exact sixCells k i h (by omega) hz
      have e (p : Fin 44) : charge k i p = 0 := by
        unfold charge
        split
        · exact small _ (by assumption) _ _ (by omega)
        rfl
      simp [e]
  · simp only [sum_add_distrib,total]
    linarith only [pool]

theorem jointLate (amount : ℚ)
    (rows : ∀ k (i : Fin 28), 7 ≤ i.val+1 → RowPrice k i)
    (pool : (∑ k, ∑ i, sparePart k i) ≤ amount * 2^20 - 709744959) :
    Edge.late * 10^6 ≤ amount :=
  pricedLate amount tailOffer 709744959 (fun _ _ _ => rfl) tailTotal rows pool

theorem pooledLate (rows : ∀ k (i : Fin 28), 7 ≤ i.val+1 → RowPrice k i)
    (pool : (∑ k, ∑ i, sparePart k i) ≤ 160464325) :
    Edge.late * 10^6 ≤ quote2753.late := by
  apply jointLate _ rows
  exact pool.trans (by change (160464325:ℚ) ≤ 870209284 / 2^20 * 2^20 - 709744959; norm_num)
#print axioms pooledLate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
