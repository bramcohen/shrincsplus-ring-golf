import ReaderMeasurePhysical2752
import ReaderGridP2752

/-! The physical gate on a completed leaf, ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure.Site
open ShrincsGolf Alias29.Shortage
open Alias29.U2752.SignerLog (sub)
open Alias29.U2752.Coupled (fillFree)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open Uniform2754.Compiler.Tape.ReaderService (record)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 550

variable {V : Type} (u : Site V)

def replayUpper : UData sub.sizes where
  cells := u.data.U.cells
  chain := u.data.U.chain
  fixedP := u.data.U.fixedP
  phys := u.data.U.phys
  W := u.data.U.W
  uavail es := u.data.U.uavail (es.map (record u.opening))
  liveOp := u.data.U.liveOp
  liveLab := u.data.U.liveLab

def available (es : History sub.sizes) := u.data.avail (es.map (record u.opening))
def hidden (es : History sub.sizes) := u.data.hid (es.map (record u.opening))

theorem replay_live : PhysLive u.replayUpper := u.data.physical

theorem replay_four :
    fams4 (K := Empty) u.replayUpper u.data.R u.data.Q u.available u.data.M u.hidden
      u.data.selected u.data.fixedIn u.data.different u.data.unique u.replay_live =
    u.data.fs u.opening := by
  funext i
  fin_cases i <;> rfl

def gate (j : Column) (w : Words (u.free j)) : ReaderGateP sub.sizes Empty V where
  Δ := u.data.layer u.plan u.options u.opening
  allSites := u.data.all_sites u.plan u.options u.opening
  Q := u.data.Q
  zavail := u.available
  M := u.data.M
  hid := u.hidden
  vs := u.data.selected
  fi := u.data.fixedIn
  vo := u.data.different
  un := u.data.unique
  R := u.data.R
  U := u.replayUpper
  pl := u.replay_live
  bg := u.data.bg u.plan u.options
  T := fillFree (u.outside j) w
  sk := secret j
  ho := by rw [u.replay_four]; exact u.data.ho u.plan u.options u.opening
  hb := u.data.hb u.plan u.options u.opening
  rs := recorded_shape u.data.Q u.data.M u.data.rawR
  us := upper_shape u.data.domain u.data.rawU
  place := by
    rw [u.replay_four]
    have h := u.install j w
    exact ⟨h.deep,h.gates,h.rest⟩

theorem gate_families (j : Column) (w : Words (u.free j)) :
    (u.gate j w).fams = u.data.fs u.opening := u.replay_four

#print axioms replay_live
#print axioms replay_four
#print axioms gate_families
end
end Uniform2752.Reader.Prep.Measure.Site
