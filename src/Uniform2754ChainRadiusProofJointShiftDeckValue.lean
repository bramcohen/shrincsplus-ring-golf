import Uniform2754ChainRadiusProofJointShiftRowValue
import Uniform2754ChainRadiusProofJointShiftRollValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open Paired.Duty.Numeric
def continuationFee (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) : Paired.Duty.Numeric.Kernel :=
  fun inc _ w => rowPrice R i n d inc false w

def deckUnit (R : ℕ) (i : Fin 3) (n : ℕ) (b : Fin 11) :=
  if b.val=7 then rowUnit R n else
    advanceUnit (Event.width i) b.val n (rollUnit (Event.width i) n (rowUnit R n) (7-(b.val+1)))

def deckFee (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (b : Fin 11) (s : Marked) :=
  if b.val=7 then rowPrice R i n d false true (Paired.Duty.start s) else
    earlyFee (Event.width i) n b.val (continuationFee R i n d) (Paired.Duty.start s)

def naturalDeck (R : ℕ) : LossDeck :=
  fun i n d b s => (deckFee R i n d b s:ℚ)/deckUnit R i n b

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
