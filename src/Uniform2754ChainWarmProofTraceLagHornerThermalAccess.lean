import Uniform2754ChainWarmProofTraceLagHornerThermogramPilot
import Uniform2754ChainWarmProofTraceLagHornerThermal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}

open Send.Sleep.PackedRates (code combine extract ready exactRounded)

def hotVector (q s p c : ℕ) := combine 0 0 (q-(c+s+p)) (code c)

theorem hotExtract {q s p c : ℕ} (hq : q ≤ 28) (hc : c < 7) (ha : c+s+p ≤ q)
    (y : ℕ) (hy : y ≤ s+p) :
    hot q (s,p,y) c = extract (hotVector q s p c) y * 2048^(c+s+p) := by
  unfold hot hotVector
  dsimp only
  rw [exactRounded _ _ _ _ _ _ (by omega) (PackedRates.ready c hc).1,(PackedRates.ready c hc).2]
  congr 2
  omega

def warmVector (q k j b s p c l : ℕ) :=
  combine (q-(k+b)-l-p) (k-j-s+l) (j+b-c) (code c)

theorem warmExtract {q k j b s p c l : ℕ} (hq : q ≤ 28) (hc : c < 7) (ha : c ≤ j+b)
    (hs : j+s ≤ k) (hl : k+b+p+l ≤ q) (y : ℕ) (hy : y ≤ s+p) :
    signal q k j b (s,p,y) c l =
    extract (warmVector q k j b s p c l) y * 2048^(c+s+p) := by
  unfold signal warmVector thermal
  dsimp only
  rw [if_pos hl,exactRounded _ _ _ _ _ _ (by omega) (PackedRates.ready c hc).1,(PackedRates.ready c hc).2]
  congr 2
  omega

#print axioms hotExtract
#print axioms warmExtract
