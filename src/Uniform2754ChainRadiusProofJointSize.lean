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

theorem packSize (cs : List Group) (b : ℕ)
    (h : ∀ c ∈ cs, c.enter+c.unit ≤ 16) :
    jointPack b 1 cs ≤ 17^span cs := by
  induction cs with
  | nil => simp [jointPack,span]
  | cons c cs ih =>
    have a := h c (by simp)
    have r := ih (fun z hz => h _ (by simp [hz]))
    rw [show span (c::cs)=c.n+span cs by simp [span]]
    simp only [jointPack,List.map_cons,List.prod_cons] at r ⊢
    simp only [one_pow,mul_one] at r ⊢
    rw [pow_add (17:ℕ)]
    refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c.n) r
    omega

theorem spanBound (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28) :
    span (coldGroups freq) ≤ 28 ∧ span (hotGroups freq) ≤ 28 := by
  have z := sizes freq
  simp [span,coldGroups,coldCodes,hotGroups,hotCodes,groupOf]
  omega

theorem safeLane (b : ℕ) (L : List Group) (sz : span L ≤ 28)
    (ok : ∀ c ∈ L,c.enter+c.unit ≤ 16) :
    jointPack b 1 (L.map (setLane 1)) < 2^128 := by
  have d : span (L.map (setLane 1)) ≤ 28 := by
    simpa [span,setLane,List.map_map,Function.comp_def] using sz
  apply lt_of_le_of_lt (packSize _ b ?_)
  · exact (Nat.pow_le_pow_right (by decide : (0:ℕ)<17) d).trans_lt (by decide +kernel)
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact ok z hz

theorem coldSize (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28) :
    jointPack 29 1 ((coldGroups freq).map (setLane 1)) < 2^128 := by
  apply safeLane _ _ (spanBound freq n).1
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact (show ∀ z ∈ coldCodes,z.1+z.2.2.1 ≤ 16 by decide) z hz

theorem hotSize (freq : Code → ℕ) (n : mass freq (fun _ => 1) ≤ 28) :
    jointPack 28 1 ((hotGroups freq).map (setLane 1)) < 2^128 := by
  apply safeLane _ _ (spanBound freq n).2
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact (show ∀ z ∈ hotCodes,z.1+z.2.2.1 ≤ 16 by decide) z hz

#print axioms coldSize
#print axioms hotSize
end Joint

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
