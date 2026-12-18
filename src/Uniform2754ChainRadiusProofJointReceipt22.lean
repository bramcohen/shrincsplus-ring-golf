import Uniform2754ChainRadiusProofJointEnvelope22
import Uniform2754ChainRadiusProofJointMixed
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

namespace LatePair

namespace Joint
open _root_.RadiusMini.R22

def marks22 : Flags := ![false,false,true,true,true,true]
def freq22 := LatePair.decode 8 0 4 3 marks22

theorem listSums (N : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range N,f i) = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih => simp only [sum_range_succ,ih,List.range_succ,List.map_append,
      List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]

theorem actual22 :
    readPrice 8 _root_.RadiusMini.R22.weight freq22 _root_.RadiusMini.R22.radix = answer := by
  have e : reverseTable 232 _root_.RadiusMini.R22.weight _root_.RadiusMini.R22.radix = rev :=
    listSums _ _
  unfold readPrice
  rw [show 29*8 = (232:ℕ) by decide,e]
  exact _root_.RadiusMini.R22.price.2

theorem scope22 (Y : ℕ → ℕ → Channel)
    (pay : ∀ i ∈ range 233,coldWeights 8 0 (hotGroups freq22)
      (quietGroups freq22) Y i * ((2^320 : ℕ):ℚ) ≤ (_root_.RadiusMini.R22.weight i : ℚ)) :
    lookup 8 0 freq22 Y ≤ (answer:ℚ) / ((2^320 : ℕ):ℚ) := by
  have small : mass freq22 (fun _ => 1) ≤ 28 := by
    rw [(sizes freq22).1,(sizes freq22).2.1,(sizes freq22).2.2.1,(sizes freq22).2.2.2]
    decide +kernel
  have safe : (∑ i ∈ range (29*8+1), _root_.RadiusMini.R22.weight i)*2^128 ≤ _root_.RadiusMini.R22.radix := by
    rw [listSums]
    exact _root_.RadiusMini.R22.price.1
  rw [←actual22]
  exact transfer 8 0 freq22 small Y _ _ (by positivity) (by unfold _root_.RadiusMini.R22.radix;positivity)
    _root_.RadiusMini.R22.weight safe pay

#print axioms actual22
#print axioms scope22
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
