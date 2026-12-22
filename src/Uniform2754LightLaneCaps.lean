import Uniform2754LightLanePass
import Uniform2754LightCountBridge

/-! UNTESTED. `pairedCapTile` through the weighted lane pass. `laneTile` is `LightCountBill.tile` with the
gate priced by `lanePass` of the continuation lanes `K h k` under the continuation menu `prev`, while the cap
factors still use the base menu `p`. `laneTile_eq` follows from `lanePass_eq`, and `pairedCapTile_lanes`
combines it with `countTile_eq` and `numericPrices_eq` for the weights `kernelPrice q prev (K h)`.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def laneGate (D R q scale k x : ℕ) (p prev : Menu) (T : _root_.Uniform2754.LightCountBill.Counts)
    (K : Bool → LaneTable) (row : ℕ → ℕ) (y z a c d : ℕ) (h : Bool) : Bool :=
  let g := 3*h.toNat + min k 2
  let v := scale * p g 0 ^ k * p g 1 ^ x * p g 2 ^ y * p g 3 ^ z * (2^24) ^ (q-k-x-y-z)
  let j := 64*g + (4+16*a+4*c+d-4)
  decide (v = 0 ∨
    999 * _root_.Uniform2754.LightPriceDigits.lanePass D R q k x y a c prev (T y z c d) (K h k)
      ≤ row j * v)

def laneTile (D R q scale k x : ℕ) (p prev : Menu) (T : _root_.Uniform2754.LightCountBill.Counts)
    (K : Bool → LaneTable) (row : ℕ → ℕ) : Bool :=
  (List.range (q-k-x+1)).all fun y =>
  (List.range (q-k-x-y+1)).all fun z =>
  (List.range (if x = 0 then 1 else 4)).all fun a =>
  (List.range (if y = 0 then 1 else 4)).all fun c =>
  (List.range (if z = 0 then 1 else 4)).all fun d =>
    let test := laneGate D R q scale k x p prev T K row y z a c d
    test false && test true

theorem laneTile_eq (D R q scale k x : ℕ) (p prev : Menu)
    (T : _root_.Uniform2754.LightCountBill.Counts) (K : Bool → LaneTable) (row : ℕ → ℕ) :
    _root_.Uniform2754.LightCountBill.tile D R q scale k x p T
      (fun h => numericPrices q k x prev (K h)) row =
      laneTile D R q scale k x p prev T K row := by
  simp only [_root_.Uniform2754.LightCountBill.tile, laneTile,
    _root_.Uniform2754.LightCountBill.gate, laneGate, lanePass_eq]

theorem pairedCapTile_lanes (u b q : ℕ) (base prev : Menu) (T : WeightTable)
    (K : Bool → LaneTable) (row : ℕ → ℕ) (k x : ℕ) :
    pairedCapTile u b q base T (fun h => kernelPrice q prev (K h)) row k x =
      laneTile (den u b) (16*radix b) q (1000 * advanceUnit u b q 1) k x base prev
        (countView T k x) K row := by
  rw [← countTile_eq]
  have views : (fun h => priceView (kernelPrice q prev (K h)) k x) =
      fun h => numericPrices q k x prev (K h) :=
    funext fun h => (numericPrices_eq q k x prev (K h)).symm
  rw [views]
  exact laneTile_eq _ _ _ _ _ _ _ _ _ _ _

#print axioms laneTile_eq
#print axioms pairedCapTile_lanes
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
