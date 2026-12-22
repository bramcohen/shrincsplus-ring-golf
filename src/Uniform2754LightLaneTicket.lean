import Uniform2754LightLaneBound
import Uniform2754LightTicketCheck

/-! UNTESTED. A kernel bound covers every arrival table, including lanes omitted by the demand test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem TicketCheck.of_lane_bound (A : TicketInputs) (t : Fin 28) (b : ℕ)
    (i : Fin 3) (T : FitMenu.WeightTable) (K : FitMenu.LaneTable)
    (ok : FitMenu.LaneBound (Event.width i) b (t.val+1) (A.menus i (6-b)) false false K) :
    TicketCheck A t b i T (FitMenu.kernelPrice (t.val+1) (A.menus i (6-b)) K) := by
  let W := FitMenu.kernelPrice (t.val+1) (A.menus i (6-b)) K
  refine Or.inr (Or.inr ?_)
  intro k hk x hx
  simp only [windowTile, List.all_eq_true, List.mem_range]
  intro y _ z _ tx _ ty _ tz _
  let w : Window := ⟨k,x,y,z,tx,ty,tz⟩
  change upperDemand A t b i T W w = true
  unfold upperDemand
  split
  · simp only [List.all_eq_true, List.mem_range]
    intro n hn e he
    split
    · rfl
    · have bound : n ≤ t.val+1-w.k := by omega
      exact decide_eq_true (ok.read w n e hk bound (by omega))
  · rfl

#print axioms TicketCheck.of_lane_bound
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
