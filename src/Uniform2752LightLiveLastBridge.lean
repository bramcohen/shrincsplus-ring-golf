import Uniform2754LightLiveLast
import Uniform2754LightLiveBridge
import Uniform2752LightLiveEndsBridge

/-! UNTESTED. Join the numeric stage-7 tile with the live bridge and the live ends. `withinCap_live` and
`capTile_live` identify `capTile` with `liveLastTile` (the window coordinates enter `value` directly);
`FittedLoad.liveFullTile` is the full numeric stock tile (stage 7 by `liveLastTile`, the four middle stages by
`liveTile` on the count view and the fixed-`k` lanes, the tail and root by `liveTailBand` and
`liveRootBand`), and `laneFullTile_live` identifies it with `laneFullTile`. No `sorry`. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32000
namespace FitMenu

open _root_.Uniform2754.LightPriceDigits (liveLastTile rangeSize liveScale)

theorem tagRangeSize_eq_rangeSize : tagRangeSize = rangeSize := rfl

theorem factor_live (q D : ℕ) (p : Menu) (h : Bool) (k x y z a c d : ℕ) :
    factor q D p h ⟨k, x, y, z, a, c, d⟩ = liveScale q D k x y z p h := by
  simp only [factor, liveScale, groupOf, S, Nat.shiftLeft_eq, Nat.pow_mul]

theorem withinCap_live (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (row : ℕ → ℕ) (h : Bool)
    (k x y z a c d : ℕ) :
    withinCap q D p f row h ⟨k, x, y, z, a, c, d⟩ =
      decide (liveScale q D k x y z p h = 0 ∨
        f h ⟨k, x, y, z, a, c, d⟩ ≤
          row (64*(3*h.toNat + min k 2) + (16*a+4*c+d)) * liveScale q D k x y z p h) := by
  have tg : tag (⟨k, x, y, z, a, c, d⟩ : Window) - 4 = 16*a+4*c+d := by
    simp only [tag]
    omega
  simp only [withinCap, factor_live, tg, groupOf]

theorem capTile_live (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ) (row : ℕ → ℕ) (k x : ℕ) :
    capTile q D p f row k x =
      liveLastTile q D k x p (fun h k x y z a c d => f h ⟨k, x, y, z, a, c, d⟩) row := by
  simp only [capTile, windowTile, liveLastTile, tagRangeSize_eq_rangeSize, withinCap_live]

#print axioms capTile_live
end FitMenu

namespace FittedLoad
open Contacts Cover Batch
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Uniform2754.LightRecordCeiling
open _root_.Uniform2754.LightPriceDigits (liveLastTile liveTile liveTailBand liveRootBand)

def liveFullTile (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) : Bool :=
  liveLastTile (t.val+1) (4000 * 2^144) k x (F.base i 0)
    (fun h k x y z a c d => F.last h ⟨k, x, y, z, a, c, d⟩ * H (t.val+1)) (tags i 0) &&
  ((List.range 4).all fun m =>
    liveTile (den (Event.width i) (7-(m+1))) (16*radix (7-(m+1))) (t.val+1)
      (1000 * advanceUnit (Event.width i) (7-(m+1)) (t.val+1) 1) k x (F.base i (m+1))
      (F.stockMenu tags slots i (7-(m+1))) (FitMenu.countView (T i (7-(m+1))) k x)
      (fun h => (S (7-(m+1))).lanes h k) (tags i (m+1))) &&
  (liveTailBand (den (Event.width i) 2) (16*radix 2) (t.val+1)
      (1000 * advanceUnit (Event.width i) 2 (t.val+1) 1) k x (F.base i 5) (F.stockMenu tags slots i 2)
      (FitMenu.countView (T i 2) k x) (fun h => (S 2).lanes h k) (slots i) (extra i) &&
    liveRootBand (den (Event.width i) 1) (16*radix 1) (t.val+1)
      (1000 * advanceUnit (Event.width i) 1 (t.val+1) 1) k x (F.base i 6) (F.stockMenu tags slots i 1)
      (FitMenu.countView (T i 1) k x) (fun h => (S 1).lanes h k) (hits i))

theorem laneFullTile_live (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :
    F.laneFullTile t tags slots extra hits T i S k x =
      F.liveFullTile t tags slots extra hits T i S k x := by
  simp only [laneFullTile, laneStockCapTile, liveFullTile, FitMenu.capTile_live,
    FitMenu.laneTile_live, FitMenu.laneTailTile_live, FitMenu.laneRootTile_live]

#print axioms liveFullTile
#print axioms laneFullTile_live
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
