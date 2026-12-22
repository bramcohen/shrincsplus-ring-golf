import Uniform2754LightStockCapTiles
import Uniform2754LightEndBands

/-! UNTESTED. The same pair of counts indexes every cap check, including the final restricted stages. The checks for different pairs need no intermediate aggregates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def stockTile (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :=
  F.stockCapTile t tags slots T i S k x &&
  (FitMenu.pairedTailTile (Event.width i) (t.val+1) (F.base i 5)
      (T i 2) (F.stockContinuation t tags slots i S 2) (slots i) (extra i) k x &&
    FitMenu.pairedRootTile (Event.width i) (t.val+1) (F.base i 6)
      (T i 1) (F.stockContinuation t tags slots i S 1) (hits i) k x)

theorem stockTile_sound {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3} {S : ℕ → FitMenu.MatrixSupply}
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      F.stockTile t tags slots extra hits T i S k x = true) :
    (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, F.stockCapTile t tags slots T i S k x = true) ∧
    F.stockEnd t tags slots extra hits T i S = true := by
  simp only [stockTile, Bool.and_eq_true] at ok
  refine ⟨fun k hk x hx => (ok k hk x hx).1, ?_⟩
  rw [stockEnd, Bool.and_eq_true]
  constructor
  · apply FitMenu.pairedTail_of_tiles
    exact fun k hk x hx => (ok k hk x hx).2.1
  · apply FitMenu.pairedRootCaps_of_tiles
    exact fun k hk x hx => (ok k hk x hx).2.2

#print axioms stockTile_sound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
