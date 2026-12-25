import Uniform2754LightStripDigits
import Uniform2752LightDirectStrips

/-! UNTESTED. The seven numeric checks account for exactly the prefix half of the live strip. The two halves use the same arrival counts. -/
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


open FittedLoad (Arrivals labelView)
open _root_.Uniform2754.LightNumericBill (StripInputs Strips stripCell stripSum checkStrips)

def TileData.stripInputs (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (i : Fin 3) (k : ℕ) : StripInputs :=
  let F := D.load t base
  let A := TicketInputs.ofGrid t F.cuts F.first (fun _ _ _ _ => 0)
  { ordinary := fun b x => labelView (A.ordinary i (b-1)) k x
    wild := fun b => A.wild i (b-1) k
    first := labelView F.first k
    counts := fun b x => FitMenu.countView (T i b) k x
    menu := fun b => (F.markedInputs t D.tags D.slots D.extra b).menus i (6-b)
    lanes := fun b => (S i b).markedTable k }

theorem TileData.stripCells (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (i : Fin 3) (k b : ℕ) :
    stripCell (t.val+1) i k (D.stripInputs t base T S i k) b =
      (D.direct t base T S).bounds b i k := by
  funext x
  simp only [stripCell, stripInputs, direct, splitBounds, fixedRate_eq, fixedRadix16_eq]

theorem TileData.liveStrip_eq (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (s : Strips) (i : Fin 3) (k : ℕ) :
    D.liveStrip t base T S s i k =
      (((List.range (t.val+2-k)).all fun x =>
        (D.load t base).liveFullTile t D.tags D.slots D.extra D.hits T i (S i) k x) &&
      checkStrips (t.val+1) i k (D.stripInputs t base T S i k) s) := by
  simp only [liveStrip, stripTest, checkStrips, stripSum, stripCells]

#print axioms TileData.liveStrip_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
