import Uniform2754LightStockTile
import Uniform2754LightLaneCaps

/-! UNTESTED. The four middle stages of `stockCapTile` through the weighted lane pass. The continuations of a
stock are `kernelPrice` of the stage menu and the stored lanes, so `FitMenu.pairedCapTile_lanes` applies:
`laneStockCapTile` replaces each `pairedCapTile` by `laneTile` (continuation menu for pricing, base menu for
cap factors), `stockCapTile_eq` identifies the two, and `stockTile_lanes_sound` derives the stock cap tiles
and the stock end from lane tiles at all `(k, x)`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def laneStockCapTile (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply) (k x : ℕ) :=
  FitMenu.capTile (t.val+1) (4000 * 2^144) (F.base i 0)
    (fun h w => F.last h w * H (t.val+1)) (tags i 0) k x &&
  (List.range 4).all fun m =>
    FitMenu.laneTile (den (Event.width i) (7-(m+1))) (16*radix (7-(m+1))) (t.val+1)
      (1000 * advanceUnit (Event.width i) (7-(m+1)) (t.val+1) 1) k x (F.base i (m+1))
      (F.stockMenu tags slots i (7-(m+1))) (FitMenu.countView (T i (7-(m+1))) k x)
      (S (7-(m+1))).lanes (tags i (m+1))

theorem stockCapTile_eq (F : FittedLoad) (t : Fin 28) (tags : Tags) (slots : Fin 3 → ℕ → ℕ)
    (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply) (k x : ℕ) :
    F.stockCapTile t tags slots T i S k x = F.laneStockCapTile t tags slots T i S k x := by
  have step (m : ℕ) :
      FitMenu.pairedCapTile (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
        (T i (7-(m+1))) (F.stockContinuation t tags slots i S (7-(m+1))) (tags i (m+1)) k x =
      FitMenu.laneTile (den (Event.width i) (7-(m+1))) (16*radix (7-(m+1))) (t.val+1)
        (1000 * advanceUnit (Event.width i) (7-(m+1)) (t.val+1) 1) k x (F.base i (m+1))
        (F.stockMenu tags slots i (7-(m+1))) (FitMenu.countView (T i (7-(m+1))) k x)
        (S (7-(m+1))).lanes (tags i (m+1)) :=
    FitMenu.pairedCapTile_lanes _ _ _ _ _ _ _ _ _ _
  simp only [stockCapTile, laneStockCapTile, step]

def laneStockTile (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :=
  F.laneStockCapTile t tags slots T i S k x &&
  (FitMenu.pairedTailTile (Event.width i) (t.val+1) (F.base i 5)
      (T i 2) (F.stockContinuation t tags slots i S 2) (slots i) (extra i) k x &&
    FitMenu.pairedRootTile (Event.width i) (t.val+1) (F.base i 6)
      (T i 1) (F.stockContinuation t tags slots i S 1) (hits i) k x)

theorem stockTile_eq (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :
    F.stockTile t tags slots extra hits T i S k x = F.laneStockTile t tags slots extra hits T i S k x := by
  simp only [stockTile, laneStockTile, stockCapTile_eq]

theorem stockTile_lanes_sound {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3} {S : ℕ → FitMenu.MatrixSupply}
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      F.laneStockTile t tags slots extra hits T i S k x = true) :
    (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, F.stockCapTile t tags slots T i S k x = true) ∧
    F.stockEnd t tags slots extra hits T i S = true :=
  stockTile_sound fun k hk x hx => by rw [stockTile_eq]; exact ok k hk x hx

#print axioms stockCapTile_eq
#print axioms stockTile_eq
#print axioms stockTile_lanes_sound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
