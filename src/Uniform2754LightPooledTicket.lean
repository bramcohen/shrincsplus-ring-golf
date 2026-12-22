import Uniform2754LightProjectedPrice
import Uniform2754LightPooledSum
import Uniform2754LightPrefixDigits

/-! UNTESTED. This route reads no per-window weight table and runs one continuation per retained tag pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem pooledTicket_eq (t : Fin 28) (cuts : Thresholds) (first : Window → ℕ)
    (b : ℕ) (hb : b < 7) (i : Fin 3) (T : FitMenu.WeightTable)
    (p : Menu) (K : FitMenu.LaneTable) (k x : ℕ) (size : k+x ≤ t.val+1) :
    markedPrefixTile t cuts first b i T (FitMenu.kernelPrice (t.val+1) p K) k x =
      let A := TicketInputs.ofGrid t cuts first (fun _ _ _ _ => 0)
      _root_.Uniform2754.LightCountBill.pooledSum (den (Event.width i) b) (16*radix b)
        (t.val+1) k x (labelView (A.ordinary i (b-1)) k x) (A.wild i (b-1) k)
        (FitMenu.countView T k x) (FitMenu.numericPrices (t.val+1) k x p K) := by
  simp only [markedPrefixTile_eq, if_neg (show b ≠ 7 by omega), FitMenu.numericPrices_eq,
    FitMenu.pooledSum_eq _ _ _ _ _ _ _ _ _ size]

#print axioms pooledTicket_eq
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
