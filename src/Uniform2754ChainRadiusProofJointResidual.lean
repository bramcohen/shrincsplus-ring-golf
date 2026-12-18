import Uniform2754ChainRadiusProofJointPair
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

set_option maxHeartbeats 800000
def keyHot : ℚ × ℕ := (8/2048,1)

def fullHot (cs : List Group) :=
  (cs.map fun c => if ((c.unit:ℚ)/2048,c.age) = keyHot then c.n else 0).sum

def keep (c : Group) : Group :=
  if ((c.unit:ℚ)/2048,c.age) = keyHot then {c with enter:=0} else c

theorem hotCap {cs : List Group} {a : ℕ} {L : List PoolBlock} (h : Hit cs a L) :
    poolCounts L keyHot ≤ fullHot cs := by
  induction h with
  | empty => exact le_rfl
  | @more cs a L i c hi tail ih =>
    simp only [poolCounts,remGroup,fullHot,List.map_cons,List.sum_cons] at *
    split <;> omega

theorem suppressed (cs : List Group) (F : ℕ → List PoolBlock → ℚ) :
    jointSweep (cs.map keep) F =
      jointSweep cs (fun a L => if poolCounts L keyHot = fullHot cs then F a L else 0) := by
  induction cs generalizing F with
  | nil => simp [jointSweep,fullHot,poolCounts]
  | cons c cs ih =>
    by_cases h : ((c.unit:ℚ)/2048,c.age)=keyHot
    · rw [List.map_cons,keep,if_pos h,jointSweep,jointSweep]
      refine sum_congr rfl fun i hi => ?_
      rw [ih]
      by_cases z : i=0
      · subst i
        simp [poolCounts,fullHot,remGroup,h]
      have zero : jointSweep cs (fun _ _ => 0) = 0 := by
        simpa using sweepScale cs 0 (fun _ _ => 1)
      have e (a : ℕ) (L : List PoolBlock) (ok : Hit cs a L) :
          poolCounts (remGroup c i::L) keyHot ≠ fullHot (c::cs) := by
        have b := hotCap ok
        have t := mem_range.mp hi
        simp only [poolCounts,fullHot,remGroup,List.map_cons,List.sum_cons,h,if_true] at *
        omega
      have q := sweepCongr cs
        (fun a L => if poolCounts (remGroup c i::L) keyHot = fullHot (c::cs)
          then F (c.lane*i+a) (remGroup c i::L) else 0)
        (fun _ _ => 0) (fun a L t => if_neg (e a L t))
      rw [q,zero]
      simp [zero_pow z]
    rw [List.map_cons,keep,if_neg h,jointSweep,jointSweep]
    refine sum_congr rfl fun i hi => ?_
    rw [ih]
    simp only [poolCounts,fullHot,remGroup,List.map_cons,List.sum_cons,h,if_false,zero_add] <;> rfl

#print axioms suppressed
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
