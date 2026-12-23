import Uniform2754LightSlotGridBridge
import Uniform2754LightArrivalMerge

/-! UNTESTED. Only the remaining count and the two colored groups affect the coefficient. The source and target may pack late arrivals at different strides. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open Paired.Duty.RefinedGate
open Paired.Duty.RefinedGate.ArrivalExpansion
open _root_.Uniform2754.LightSlotGrid (table_entry groups_le)

def strideWindow (q r : ℕ) (w : Window) : Window :=
  ⟨r-(q-w.k-w.x),0,w.y,w.z,0,w.ty,w.tz⟩

theorem arrival_stride (u b q r : ℕ) (w : Window) (n e : ℕ)
    (size : w.k+w.x+w.y+w.z ≤ q) (hy : w.y = 0 → w.ty = 0) (hz : w.z = 0 → w.tz = 0)
    (room : q-w.k-w.x ≤ r) (hn : n ≤ q-w.k-w.x) (he : e ≤ n) :
    arrival u b r (strideWindow q r w) n e = arrival u b q w n e := by
  let v := strideWindow q r w
  have left : r-v.k-v.x = q-w.k-w.x := by simp only [v, strideWindow]; omega
  have vs : v.k+v.x+v.y+v.z ≤ r := by simp only [v, strideWindow]; omega
  have same : ArrivalExpansion.groups v u b r = ArrivalExpansion.groups w u b q := by
    simp only [ArrivalExpansion.groups, left] <;> rfl
  have cq := groups_le w u b q size hy hz
  have cr := groups_le v u b r vs hy hz
  rw [arrival_eq, arrival_eq, incomingWord_expansion, incomingWord_expansion]
  change ArrivalExpansion.entry r (ArrivalExpansion.groups v u b r) n e =
    ArrivalExpansion.entry q (ArrivalExpansion.groups w u b q) n e
  rw [← table_entry r _ cr n (by omega) e he,
    ← table_entry q _ cq n (by omega) e he, same]

#print axioms arrival_stride
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
