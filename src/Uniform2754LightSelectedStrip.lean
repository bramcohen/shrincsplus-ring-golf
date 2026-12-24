import Uniform2754LightTraceCheck
import Uniform2754LightSavedRows

/-! UNTESTED. The strip evaluator only needs new trace rows for the nine large loads. Select cached public rows before constructing the numeric checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (TraceRows Strips JointStrip)

abbrev LateRows (data : Fin 28 → TileData) :=
  ∀ t : Fin 28, 19 ≤ t.val → ∀ i, TraceRows (traceSetup t (data t).cuts i)

def selectedRows {data : Fin 28 → TileData} (late : LateRows data)
    (t : Fin 28) (lo : 3 ≤ t.val) (base : Fin 3 → ℕ → Menu) (i : Fin 3) :
    TraceRows (traceSetup t ((data t).load t base).cuts i) := by
  change TraceRows (traceSetup t (if t.val ≤ 18 then settingsAt t else (data t).cuts) i)
  if hi : t.val ≤ 18 then
    rw [if_pos hi]
    exact publicRows t (by omega) hi i
  else
    rw [if_neg hi]
    exact late t (by omega) i

def selectedStrip {data : Fin 28 → TileData} (late : LateRows data)
    (t : Fin 28) (lo : 3 ≤ t.val) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (i : Fin 3) (k : ℕ) : JointStrip :=
  (data t).traceStrip t base T S i k (selectedRows late t lo base i)

theorem selectedStrip_eq {data : Fin 28 → TileData} (late : LateRows data)
    (t : Fin 28) (lo : 3 ≤ t.val) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (s : Strips) (i : Fin 3) (k : ℕ) :
    (selectedStrip late t lo base T S i k).traceCheck (t.val+1) i k s =
      (data t).liveStrip t base T S s i k := by
  let r := selectedRows late t lo base i
  refine Eq.trans (JointStrip.traceCheck_eq r (selectedStrip late t lo base T S i k)
    (t.val+1) i k s rfl) ?_
  exact (data t).trace_check t base T S s i k r

#print axioms selectedStrip_eq
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
