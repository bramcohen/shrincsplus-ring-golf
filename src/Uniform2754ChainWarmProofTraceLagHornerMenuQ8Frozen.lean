import Uniform2754WarmNumerals
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Total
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


namespace EightMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

open Forward.RoundedRates.Direct.Inverse
open Forward.RoundedRates.Direct.Inverse.Frames
open WarmCore.Intake.Light.Lag.Horner.WideCohort8
set_option maxHeartbeats 450000000

def selector (m : ℕ) : Fin 4 :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3

def billAt (m k : ℕ) := compute8 (selector m) k m

/- Each row covers one mask, including the zero entries. The Cash
modules independently check the cached values against the invoice. -/
private def invoices : Array ℕ := warmArray% 135 (fun i =>
  billAt (i / 9 + 1) (i % 9))

def frozen (m k : ℕ) :=
  if 0 < m ∧ m < 16 ∧ k ≤ 8 then invoices.getD ((m-1)*9+k) 0 else 0

theorem priceVia (m k : ℕ) : compute8 (selector m) k m ≤ billAt m k := le_rfl
