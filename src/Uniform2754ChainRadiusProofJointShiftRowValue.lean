import Uniform2754ChainRadiusProofJointShiftMenu
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



def rowUnit (R n : ℕ) := 4096^n * (8 * 23120^(n+1) * R)

def rowWeight (n u : ℕ) (w : Window) (j : ℕ) :=
  let E := j%(n+1)
  let L := j/(n+1)
  let z := _root_.Alias29.Radix.unpack (Paired.Duty.RefinedGate.capBase w u 7 n) (Paired.Duty.RefinedGate.capCode w u 7 n) j
  if w.k+w.x+E+L ≤ n then
    z * 4096^(n-(E+L)) * 23120^(n-(w.k+E+L)) else 0

def rowPrice (R : ℕ) (i : Fin 3) (n : ℕ) (d : Fin 4) (inc fst : Bool) (w : Window) :=
  ∑ j ∈ range ((n+1)^2), rowWeight n (Event.width i) w j *
    menuInteger R i n d inc fst w (j%(n+1)) (j/(n+1))

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
