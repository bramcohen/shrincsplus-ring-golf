import Uniform2753Tail
import Uniform2754ChainPrefixProofTrace3U16Total
import Uniform2754ChainPrefixProofTrace3U32Total
import Uniform2754ChainPrefixProofTrace3U64Total
import Uniform2754ChainPrefixProofRollFour
import Uniform2754ChainPrefixProofSimple4U32Total
import Uniform2754ChainPrefixProofMiddle5U16Total
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
open Finset Ordered.Census
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def initial (k : Fin 3) (i : Fin 28) : Prop :=
  i = 2 ∨ (i = 3 ∧ (k = 0 ∨ k = 1)) ∨ (i = 4 ∧ k = 0)

theorem earlyPrice {k : Fin 3} {i : Fin 28} (h : initial k i) :
    (∑ p, charge k i p) ≤ (tailOffer k i : ℚ) := by
  rcases h with rfl | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl | rfl
    · rw [show tailOffer 0 2 = 78 by decide, Nat.cast_ofNat]
      exact totalTrace3U16 16
    · rw [show tailOffer 1 2 = 6 by decide, Nat.cast_ofNat]
      exact totalTrace3U32 16
    · rw [show tailOffer 2 2 = 1 by decide, Nat.cast_one]
      exact totalTrace3U64 16
  · rw [show tailOffer 0 3 = 745299 by decide, Nat.cast_ofNat]
    exact totalRoll4U16 16
  · rw [show tailOffer 1 3 = 39544 by decide, Nat.cast_ofNat]
    exact totalSimple4U32 16
  · rw [show tailOffer 0 4 = 3870819 by decide, Nat.cast_ofNat]
    exact totalMiddle5U16 16

theorem remaining (r : Fin 3 → Fin 28 → ℕ) (h : (∑ k, ∑ i, r k i) ≤ 160464325)
    (rest : ∀ k (i : Fin 28), 3 ≤ i.val+1 → ¬ initial k i →
      (∑ p, charge k i p) ≤ ((tailOffer k i + r k i : ℕ) : ℚ)) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  apply fit _ (tailRoom r h)
  intro k i hi
  by_cases hz : initial k i
  · exact (earlyPrice hz).trans (by exact_mod_cast Nat.le_add_right (tailOffer k i) (r k i))
  exact rest k i hi hz
#print axioms earlyPrice
#print axioms remaining
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
