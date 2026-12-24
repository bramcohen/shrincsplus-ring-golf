import Uniform2754LightStockLanes

/-! UNTESTED. Lane pricing for the two end stages. `pairedPass_lanes` writes `pairedPass` with weights
`kernelPrice q prev K` as `lanePass` of the count view and the lanes `K w.k` (through `countPass_eq`,
`numericPrices_eq` and `lanePass_eq`). `laneBill` is the resulting bill, `bandTile_congr` swaps the bill inside
`bandTile`, `laneTailTile` and `laneRootTile` are `pairedTailTile` and `pairedRootTile` with that bill, and
`FittedLoad.laneFullTile` is the stock tile with every stage priced by lanes; `stockTile_full_eq` identifies it
with `stockTile` and `stockTile_full_sound` gives the stock cap tiles and stock end from it. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem pairedPass_lanes (u b q : ℕ) (prev : Menu) (T : WeightTable) (K : LaneTable) (w : Window) :
    pairedPass u b q T (kernelPrice q prev K) w =
      _root_.Uniform2754.LightPriceDigits.lanePass (den u b) (16*radix b) q w.k w.x w.y w.tx w.ty
        prev (countView T w.k w.x w.y w.z w.ty w.tz) (K w.k) := by
  rw [← countPass_eq, ← lanePass_eq, numericPrices_eq]

def laneBill (u b q : ℕ) (prev : Menu) (T : WeightTable) (K : Bool → LaneTable) :
    Bool → Window → ℕ := fun h w =>
  999 * _root_.Uniform2754.LightPriceDigits.lanePass (den u b) (16*radix b) q w.k w.x w.y w.tx w.ty
    prev (countView T w.k w.x w.y w.z w.ty w.tz) (K h w.k)

theorem laneBill_eq (u b q : ℕ) (prev : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (h : Bool) (w : Window) :
    999 * pairedPass u b q T (kernelPrice q prev (K h)) w = laneBill u b q prev T K h w := by
  rw [pairedPass_lanes]
  rfl

theorem bandTile_congr (q D : ℕ) (p : Menu) (f g : Bool → Window → ℕ)
    (same : ∀ h w, f h w = g h w) : bandTile q D p f = bandTile q D p g := by
  have : f = g := funext fun h => funext fun w => same h w
  rw [this]

def laneTailTile (u q : ℕ) (base prev : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (slots extra : ℕ → ℕ) (k x : ℕ) :=
  let test := bandTile q (1000 * advanceUnit u 2 q 1) base (laneBill u 2 q prev T K)
  test 16 (fun n => 4*(n%16)) slots k x &&
    test 8 (fun n => 16*(n/2%4)+4*(n%2)+1) extra k x

def laneRootTile (u q : ℕ) (base prev : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (hits : ℕ → ℕ) :=
  bandTile q (1000 * advanceUnit u 1 q 1) base (laneBill u 1 q prev T K) 4 (fun n => 16*(n%4)) hits

theorem pairedTailTile_lanes (u q : ℕ) (base prev : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (slots extra : ℕ → ℕ) (k x : ℕ) :
    pairedTailTile u q base T (fun h => kernelPrice q prev (K h)) slots extra k x =
      laneTailTile u q base prev T K slots extra k x := by
  have e : bandTile q (1000 * advanceUnit u 2 q 1) base
      (fun h w => 999 * pairedPass u 2 q T (kernelPrice q prev (K h)) w) =
      bandTile q (1000 * advanceUnit u 2 q 1) base (laneBill u 2 q prev T K) :=
    bandTile_congr _ _ _ _ _ (laneBill_eq u 2 q prev T K)
  simp only [pairedTailTile, laneTailTile, e]

theorem pairedRootTile_lanes (u q : ℕ) (base prev : Menu) (T : WeightTable) (K : Bool → LaneTable)
    (hits : ℕ → ℕ) :
    pairedRootTile u q base T (fun h => kernelPrice q prev (K h)) hits =
      laneRootTile u q base prev T K hits := by
  have e : bandTile q (1000 * advanceUnit u 1 q 1) base
      (fun h w => 999 * pairedPass u 1 q T (kernelPrice q prev (K h)) w) =
      bandTile q (1000 * advanceUnit u 1 q 1) base (laneBill u 1 q prev T K) :=
    bandTile_congr _ _ _ _ _ (laneBill_eq u 1 q prev T K)
  simp only [pairedRootTile, laneRootTile, e]

#print axioms pairedPass_lanes
#print axioms pairedTailTile_lanes
#print axioms pairedRootTile_lanes
end FitMenu

namespace FittedLoad
open Contacts Cover Batch
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open _root_.Uniform2754.LightRecordCeiling
set_option maxRecDepth 32000

def laneFullTile (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :=
  F.laneStockCapTile t tags slots T i S k x &&
  (FitMenu.laneTailTile (Event.width i) (t.val+1) (F.base i 5) (F.stockMenu tags slots i 2)
      (T i 2) (S 2).lanes (slots i) (extra i) k x &&
    FitMenu.laneRootTile (Event.width i) (t.val+1) (F.base i 6) (F.stockMenu tags slots i 1)
      (T i 1) (S 1).lanes (hits i) k x)

theorem stockTile_full_eq (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots extra hits : Fin 3 → ℕ → ℕ) (T : Arrivals) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply)
    (k x : ℕ) :
    F.stockTile t tags slots extra hits T i S k x = F.laneFullTile t tags slots extra hits T i S k x := by
  have tail : FitMenu.pairedTailTile (Event.width i) (t.val+1) (F.base i 5)
      (T i 2) (F.stockContinuation t tags slots i S 2) (slots i) (extra i) k x =
      FitMenu.laneTailTile (Event.width i) (t.val+1) (F.base i 5) (F.stockMenu tags slots i 2)
        (T i 2) (S 2).lanes (slots i) (extra i) k x :=
    FitMenu.pairedTailTile_lanes _ _ _ _ _ _ _ _ _ _
  have root : FitMenu.pairedRootTile (Event.width i) (t.val+1) (F.base i 6)
      (T i 1) (F.stockContinuation t tags slots i S 1) (hits i) k x =
      FitMenu.laneRootTile (Event.width i) (t.val+1) (F.base i 6) (F.stockMenu tags slots i 1)
        (T i 1) (S 1).lanes (hits i) k x := by
    exact congrFun (congrFun (FitMenu.pairedRootTile_lanes (Event.width i) (t.val+1) (F.base i 6)
      (F.stockMenu tags slots i 1) (T i 1) (S 1).lanes (hits i)) k) x
  rw [stockTile_eq]
  simp only [laneStockTile, laneFullTile, tail, root]

theorem stockTile_full_sound {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3} {S : ℕ → FitMenu.MatrixSupply}
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      F.laneFullTile t tags slots extra hits T i S k x = true) :
    (∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k, F.stockCapTile t tags slots T i S k x = true) ∧
    F.stockEnd t tags slots extra hits T i S = true :=
  stockTile_sound fun k hk x hx => by rw [stockTile_full_eq]; exact ok k hk x hx

#print axioms stockTile_full_eq
#print axioms stockTile_full_sound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
