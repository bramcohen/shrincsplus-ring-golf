import Uniform2754IncompleteRateInterval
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
namespace Stem

def priceAt (y : ℤ) (L h c : ℕ) (u : Spot) (v : ℚ) :=
  c * v + ∑ i ∈ range h,
    (countHits (L*size i + 1) (intervalStart y u i) (size (11+i-u.1)) : ℚ) *
      max (layerRate u i - v) 0

theorem ceilingAt (L h c : ℕ) (y : ℤ) (b : ℕ → Spot → ℚ) (u : Spot)
    (nn : 0 ≤ b c u) (age : u.1 < 11) (width : L * size h ≤ 2048) :
    Grouped.ceiling ⟨h,L,y,[]⟩ b c u = priceAt y L h c u (b c u) := by
  rw [ceilingByLayer _ _ _ _ _ _ nn,priceAt]
  congr 1
  apply sum_congr rfl
  intro i hi
  have sl : size i ≤ size h := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℤ)) (mem_range.mp hi).le
  have le := mul_le_mul_of_nonneg_left sl (by positivity : 0 ≤ (L:ℤ))
  rw [layerCount _ _ _ _ age (by omega)]

#print axioms ceilingAt
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
