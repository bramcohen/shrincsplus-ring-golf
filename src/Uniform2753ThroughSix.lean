import Uniform2753Early
import Uniform2754ChainPrefixProofSimple4U64Total
import Uniform2754ChainPrefixProofLeanOnly5U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly5U64QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U16QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U32QuickTotal
import Uniform2754ChainPrefixProofLeanOnly6U64QuickTotal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
open Finset Ordered.Census
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

def atPrice (k : Fin 3) (i : Fin 28) := (∑ p, charge k i p) ≤ (tailOffer k i : ℚ)

theorem sixCells (k : Fin 3) (i : Fin 28) (lo : 3 ≤ i.val+1) (hi : i.val+1 ≤ 6)
    (h : ¬ initial k i) : atPrice k i := by
  have cases : (k = 2 ∧ i = 3) ∨ (k = 1 ∧ i = 4) ∨ (k = 2 ∧ i = 4) ∨
      (k = 0 ∧ i = 5) ∨ (k = 1 ∧ i = 5) ∨ (k = 2 ∧ i = 5) := by
    unfold initial at h
    omega
  unfold atPrice
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show tailOffer 2 3 = 320 by decide, Nat.cast_ofNat]
    exact totalSimple4U64 16
  · rw [show tailOffer 1 4 = 596996 by decide, Nat.cast_ofNat]
    exact totalLeanOnly5U32 16
  · rw [show tailOffer 2 4 = 8515 by decide, Nat.cast_ofNat]
    exact totalLeanOnly5U64 16
  · rw [show tailOffer 0 5 = 8189112 by decide, Nat.cast_ofNat]
    exact totalRollSix 16
  · rw [show tailOffer 1 5 = 2774833 by decide, Nat.cast_ofNat]
    exact totalLeanOnly6U32 16
  · rw [show tailOffer 2 5 = 109062 by decide, Nat.cast_ofNat]
    exact totalLeanOnly6U64 16

theorem fromSeven (r : Fin 3 → Fin 28 → ℕ) (h : (∑ k, ∑ i, r k i) ≤ 160464325)
    (rest : ∀ k (i : Fin 28), 7 ≤ i.val+1 →
      (∑ p, charge k i p) ≤ ((tailOffer k i + r k i : ℕ) : ℚ)) :
    Edge.late * 10^6 ≤ batchedTargets.late := by
  apply remaining r h
  intro k i hi hn
  by_cases low : i.val+1 ≤ 6
  · exact le_trans (sixCells k i hi low hn) (by exact_mod_cast Nat.le_add_right (tailOffer k i) (r k i))
  exact rest k i (by omega)
#print axioms fromSeven
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.PooledRows
