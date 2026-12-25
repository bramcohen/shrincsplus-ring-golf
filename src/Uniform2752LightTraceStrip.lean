import Uniform2754LightTraceRows
import Uniform2752LightJointStripBridge

/-! UNTESTED. The same saved states that discharge the flight supply the two count fields of every numeric strip. -/
set_option autoImplicit false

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


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward.RoundedRates.Direct.Inverse.LeanBridge (binding)
open FittedLoad (Arrivals)
open _root_.Uniform2754.LightNumericBill (JointStrip TraceRows Strips)

def traceSetup (t : Fin 28) (cuts : Thresholds) (i : Fin 3) :=
  binding grid (Event.width i) (t.val+1) (cuts i t).1 (cuts i t).2

theorem flight_of_trace {t : Fin 28} {cuts : Thresholds}
    (r : ∀ i, TraceRows (traceSetup t cuts i)) : Reuse.Check grid cuts t :=
  fun _ i => (r i).passed

def TileData.traceStrip (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (i : Fin 3) (k : ℕ)
    (r : TraceRows (traceSetup t (D.load t base).cuts i)) : JointStrip :=
  { D.joint t base T S i k with ordinary := r.ordinary k, wild := r.wild k }

theorem TileData.trace_check (D : TileData) (t : Fin 28) (base : Fin 3 → ℕ → Menu)
    (T : Arrivals) (S : Stock) (s : Strips) (i : Fin 3) (k : ℕ)
    (r : TraceRows (traceSetup t (D.load t base).cuts i)) :
    (D.traceStrip t base T S i k r).check (t.val+1) i k s =
      D.liveStrip t base T S s i k := by
  have ordinary : r.ordinary k = (D.joint t base T S i k).ordinary := by
    funext b x
    exact r.ordinary_eq k b x
  have wild : r.wild k = (D.joint t base T S i k).wild := by
    funext b
    exact r.wild_eq k b
  rw [← D.joint_check, traceStrip, ordinary, wild] <;> rfl

#print axioms flight_of_trace
#print axioms TileData.trace_check
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
