import Uniform2754LightWarmCuts

/-! UNTESTED. The saved cutoff schedule agrees with the computed warm pair: for 7 <= t <= 18 (loads 8 to 19) warmPair i (t+1) equals settingsAt t i t, checked by kernel evaluation case by case, so warmCuts t i t is the warm pair at every load from 8 to 28. No sorry. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad

theorem warmPair_past (t : Fin 28) (h7 : 7 ≤ t.val) (h18 : t.val ≤ 18) (i : Fin 3) :
    warmPair i (t.val+1) = settingsAt t i t := by
  have key : ∀ t : Fin 28, ∀ i : Fin 3, 7 ≤ t.val → t.val ≤ 18 →
      warmPair i (t.val+1) = settingsAt t i t := by decide +kernel
  exact key t i h7 h18

theorem warmCuts_eq_pair (t : Fin 28) (h7 : 7 ≤ t.val) (h18 : t.val ≤ 18) (i : Fin 3) :
    warmCuts t i t = warmPair i (t.val+1) := by
  rw [warmCuts, if_pos h18, warmPair_past t h7 h18 i]

#print axioms warmPair_past
#print axioms warmCuts_eq_pair
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
