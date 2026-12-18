import Uniform2754ChainRadiusProofMask
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace Sparse

def allowance (q : ℕ) (d : Fin 4) (u : ℕ) : Bool :=
 let s := program q d
 empty s.first s.depth 254 (Ordinary2754.Second.need q (Ordinary2754.cap q) (28+d.val+1) 512 - u) 1 &&
 empty s.first s.depth 254 (256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-u) 0

def debit (d : Fin 4) (a b : ℕ) : ℕ := (2^(d.val+1)-2)*a + 2^(d.val+1)*b

def clear (q : ℕ) := [0,1,2,3].all fun d : Fin 4 =>
 (List.range (q+1)).all fun a =>
 (List.range (min 4 a+1)).all fun b => allowance q d (debit d a b)

set_option maxHeartbeats 20000000
theorem allSmall : ([3,4,5,6,7,8,9,10].all clear) = true := by decide +kernel

end Sparse
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
