import Uniform2752LightDirectTerminal
import Uniform2754LightFittedStrip

/-! UNTESTED. Fit all later prices from the cuts and base menus. The seed supplies only the source functions, counts and lanes. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open _root_.Uniform2754.LightNumericBill (JointStrip fitTable fittedStrip_price)

variable (base : Fin 28 → Fin 3 → ℕ → Menu) (cuts : Fin 28 → Thresholds)

def seedTile (t : Fin 28) : TileData where
  cuts := cuts t
  first := ((packedAt (cuts t) 0 (base t) t).load t).first
  last := ((packedAt (cuts t) 0 (base t) t).load t).last
  tags := fun _ _ _ => 0
  slots := fun _ _ => 0
  extra := fun _ _ => 0
  hits := fun _ _ => 0
  bounds := fun _ _ _ _ => 0

def seedStrips (t : Fin 28) (i : Fin 3) (k : ℕ) : JointStrip :=
  (seedTile base cuts t).joint t (base t)
    (FittedLoad.sharedArrivals lastIndex t (sharedRates FittedLoad.noKeep noData))
    (emptyStock.stock (base t)) i k

def fittedTiles (t : Fin 28) : TileData :=
  let f := fun i => fitTable (t.val+1) i (seedStrips base cuts t i)
  { seedTile base cuts t with
    tags := fun i => (f i).tags
    slots := fun i => (f i).slots
    extra := fun i => (f i).extra
    hits := fun i => (f i).hits }

theorem fittedTiles_price (rows : LateRows (fittedTiles base cuts))
    (t : Fin 28) (lo : 3 ≤ t.val) (i : Fin 3) (k : ℕ) :
    (directFamily base (fittedTiles base cuts) rows t lo i k).priceCheck (t.val+1) i k = true :=
  fittedStrip_price (t.val+1) i (seedStrips base cuts t i) k

#print axioms fittedTiles_price
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
