import Uniform2754IncompleteSideChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

theorem subCeiling (L y : ℤ) {h H c C : ℕ} (hh : h ≤ H) (hc : c ≤ C)
    {b d : ℕ → Spot → ℚ} (z : Spot) (nn : 0 ≤ b C z) (eq : d c z = b C z) :
    Grouped.ceiling ⟨h,L,y,[]⟩ d c z ≤ Grouped.ceiling ⟨H,L,y,[]⟩ b C z := by
  have dn : 0 ≤ d c z := eq.symm ▸ nn
  rw [ceilingByLayer _ _ _ _ _ _ dn,ceilingByLayer _ _ _ _ _ _ nn,eq]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) nn) ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hh) fun i _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

theorem subFee {m M L h H c C : ℕ} {p : ℚ} {b d : ℕ → Spot → ℚ}
    (hm : M ≤ m) (hh : h ≤ H) (hc : c ≤ C) (hp : 0 ≤ p)
    (nn : ∀ i z, 0 ≤ b i z) (eq : ∀ z, d c z = b C z) (y : ℤ) (z : Spot) :
    unitFee m p (scalarBonus L h c d p y) z ≤ unitFee M p (scalarBonus L H C b p y) z := by
  by_cases eligible : m ≤ z.1
  · rw [unitFee,unitFee,if_pos eligible,if_pos (hm.trans eligible)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (subCeiling L y hh hc z (nn C z) (eq z)) hp)) (basicNN hp z)
  rw [unitFee,if_neg eligible]
  exact unitNN M hp (scalarBonusOne L H C nn hp y) z

theorem subEntry {m M L h H c C scale v : ℕ} {p : ℚ} {b d : ℕ → Spot → ℚ} {g y : ℤ}
    (hm : M ≤ m) (hh : h ≤ H) (hc : c ≤ C) (hp : 0 ≤ p)
    (nn : ∀ i z, 0 ≤ b i z) (nd : ∀ i z, 0 ≤ d i z) (eq : ∀ z, d c z = b C z)
    (price : Entry M L H C p b g y scale v) : Entry m L h c p d g y scale v := by
  obtain ⟨arc,A,lim⟩ := price
  refine ⟨arc,⟨A.positive,fun z _ => unitNN m hp (scalarBonusOne L h c nd hp y) z,?_⟩,lim⟩
  intro r lo lt z hz
  exact (mul_le_mul_of_nonneg_right (subFee (L:=L) hm hh hc hp nn eq y z) (Nat.cast_nonneg _)).trans
    (A.covers r lo lt z hz)

#print axioms subEntry
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
