import Uniform2754LightStockCaps
import Uniform2754LightArrivalStripe

/-! UNTESTED. Each stage checks a single representative per combined count. The cap checks keep k and x separate because their prices still depend on k. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def stripeArrivals (T : Arrivals) : Arrivals := fun i b => FitMenu.mergeArrivals (T i b)

def stripeTest (t : Fin 28) (T : Arrivals) (i : Fin 3) (b r : ℕ) :=
  if b ≤ 2 then
    FitMenu.limitedArrivalTile (Event.width i) b (t.val+1) (FitMenu.tailLimit b) (T i b) r 0
  else FitMenu.arrivalTile (Event.width i) b (t.val+1) (T i b) r 0

theorem StockCaps.of_stripes {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    {S : ℕ → FitMenu.MatrixSupply}
    (arr : ∀ b, 1 ≤ b → b ≤ 6 → ∀ r ≤ t.val+1, stripeTest t T i b r = true)
    (last : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, FitMenu.capTile (t.val+1) (4000 * 2^144)
      (F.base i 0) (fun h w => F.last h w * H (t.val+1)) (tags i 0) k x = true)
    (step : ∀ m < 4, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      FitMenu.pairedCapTile (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
        (stripeArrivals T i (7-(m+1))) (F.stockContinuation t tags slots i S (7-(m+1)))
        (tags i (m+1)) k x = true)
    (tail : FitMenu.pairedTail (Event.width i) (t.val+1) (F.base i 5)
      (stripeArrivals T i 2) (F.stockContinuation t tags slots i S 2) (slots i) (extra i) = true)
    (root : FitMenu.pairedRootCaps (Event.width i) (t.val+1) (F.base i 6)
      (stripeArrivals T i 1) (F.stockContinuation t tags slots i S 1) (hits i) = true) :
    F.StockCaps t tags slots extra hits (stripeArrivals T) i S := by
  refine ⟨?_, ?_, last, step, tail, root⟩
  · intro b lo hi k hk x hx
    rw [stripeArrivals, FitMenu.limitedArrivalTile_merge]
    simpa only [stripeTest, if_pos hi] using arr b lo (by omega) (k+x) (by omega)
  · intro b lo hi k hk x hx
    rw [stripeArrivals, FitMenu.arrivalTile_merge]
    simpa only [stripeTest, if_neg (show ¬ b ≤ 2 by omega)] using arr b (by omega) hi (k+x) (by omega)

#print axioms StockCaps.of_stripes
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
