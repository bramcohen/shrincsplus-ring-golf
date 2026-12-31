import Uniform2754ChainRimWarmBoard
import Uniform2754ChainRimWarmKernel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial ChainRim.PackedRow
def together (ctx : Context) (q : ℕ) (p : ℕ → ℚ[X]) (t : ℕ → ℕ → ℚ[X]) :=
 ∑ s ∈ range (ctx.extra+1), ∑ r ∈ range (q+1),
   maskedCost q ctx.common (Temperature.cost ctx s)
    (p r*t s r)
variable {f : Quote Menu} {g : Quote Cards}
def menuCost (W : Library) (q : ℕ) (d : Fin 4) (count : ℕ) (m v : Mask) (c : Cell) :=
 ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
   together c.ctx q (W.P q d count m b) (W.T q d c.limit v b)
