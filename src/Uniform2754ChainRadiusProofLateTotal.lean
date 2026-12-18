import Uniform2754ChainRadiusProofLateBound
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


open Pilot _root_.Uniform2754Radius
def ticks (s : ℕ) : ℕ :=
  ([888206340657799846635310695105728636, 99563970352716562816524399960696362, 99688047084920416754954667894971175, 268800157649397038643982939029034, 100860062984824370730171696329051985, 266460988813325373487092915397524, 266437755892303276676110940421901, 0, 152862982007468677598602363727929844, 409487403188664801044721425425257, 409410348961205323538295922625490, 0, 414175163167914867344034343624892, 0, 0, 0] : List ℕ).getD s 0

theorem tickPay (u s : ℕ) (hs : s<16) :
    priceRow u 0 {0} startG choiceR (maskAt s) 0 * 2^180 ≤ (ticks s:ℚ) := by
  interval_cases s
  · have e : maskAt 0 = ∅ := by ext i; rw [memAt]; fin_cases i <;> decide +kernel
    rw [e,show ticks 0 = 888206340657799846635310695105728636 by decide +kernel,Nat.cast_ofNat]
    exact Pilot.payFirst u
  · exact feeBound u 1 11936256 17250032 4069787267157230708348950286772891 19660161718292492924859598841725059063 99563970352716562816524399960696362 [0] raw1 (by decide +kernel) quote1 (by decide +kernel)
  · exact feeBound u 2 11941632 17262032 4069787267157230708348950286772891 19660161718292492924859598841725059063 99688047084920416754954667894971175 [1] raw2 (by decide +kernel) quote2 (by decide +kernel)
  · exact feeBound u 3 7763712 14437760 8085103923637755533831724165928 42270130972339102409904222192023531 268800157649397038643982939029034 [0, 1] raw3 (by decide +kernel) quote3 (by decide +kernel)
  · exact feeBound u 4 12011328 17349600 4134654520153103854890393159358418 19824616847425719385802350839766051820 100860062984824370730171696329051985 [2] raw4 (by decide +kernel) quote4 (by decide +kernel)
  · exact feeBound u 5 7699808 14315776 8085103923637755533831724165928 42270130972339102409904222192023531 266460988813325373487092915397524 [0, 2] raw5 (by decide +kernel) quote5 (by decide +kernel)
  · exact feeBound u 6 7694688 14310080 8085103923637755533831724165928 42270130972339102409904222192023531 266437755892303276676110940421901 [1, 2] raw6 (by decide +kernel) quote6 (by decide +kernel)
  · exact feeBound u 7 1066544 2133088 0 0 0 [0, 1, 2] raw7 (by decide +kernel) quote7 (by decide +kernel)
  · exact feeBound u 8 35014720 40301232 7893620555524697284900540421613961 30302220268983098358122191852836073696 152862982007468677598602363727929844 [3] raw8 (by decide +kernel) quote8 (by decide +kernel)
  · exact feeBound u 9 39272128 45894608 15028508830096624725029564826587 64820625332036952417544097933215897 409487403188664801044721425425257 [0, 3] raw9 (by decide +kernel) quote9 (by decide +kernel)
  · exact feeBound u 10 39272640 45893872 15028508830096624725029564826587 64820625332036952417544097933215897 409410348961205323538295922625490 [1, 3] raw10 (by decide +kernel) quote10 (by decide +kernel)
  · exact feeBound u 11 17660512 18750176 0 0 0 [0, 1, 3] raw11 (by decide +kernel) quote11 (by decide +kernel)
  · exact feeBound u 12 148574720 155247776 15028508830096624725029564826587 64820625332036952417544097933215897 414175163167914867344034343624892 [2, 3] raw12 (by decide +kernel) quote12 (by decide +kernel)
  · exact feeBound u 13 113865280 114949120 0 0 0 [0, 2, 3] raw13 (by decide +kernel) quote13 (by decide +kernel)
  · exact feeBound u 14 524880000 525959296 0 0 0 [1, 2, 3] raw14 (by decide +kernel) quote14 (by decide +kernel)
  · exact feeBound u 15 0 0 0 0 0 [0, 1, 2, 3] raw15 (by decide +kernel) quote15 (by decide +kernel)

theorem tickTotal : ∑ v : Mask, ticks (indexOf v) = 1343216174905402685216298061504902100 := by
  have eq : ∑ v : Mask, ticks (indexOf v) = ∑ s ∈ range 16, ticks s := by
    refine sum_bij (fun v _ => indexOf v) (fun v _ => mem_range.mpr (indexLow v)) ?_ ?_ (fun _ _ => rfl)
    · intro v _ w _ e
      rw [←rebuild v,e,rebuild]
    intro s hs
    exact ⟨maskAt s,mem_univ _,indexAt s (mem_range.mp hs)⟩
  rw [eq]
  decide +kernel

theorem pilotTotal (u : ℕ) :
    total8 afterT u (radiusPrice 0 {0} startG choiceR) ≤
      (1343216174905402685216298061504902100:ℚ) / 2^180 := by
  have t := Sparse.totalPair (d:=0) (m:={0}) (r:=choiceR) u dom (by decide) (by decide)
    (by decide +kernel) (scale:=2^180) (by positivity) (fun v => ticks (indexOf v)) (by decide +kernel)
    (fun v => by
      have p := tickPay u (indexOf v) (indexLow v)
      rw [rebuild] at p
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using p)
  rw [tickTotal,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at t
  exact t

#print axioms pilotTotal
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
