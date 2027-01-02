import Uniform2752NonceMixedTrace
import Uniform2752NonceMixedExit
import Uniform2752NonceFocusedReplay

/-! NonceMixedTrace2752. Validate the focused decision at a reached prefix. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached.Route (height)
open Uniform2752.Digest (Place)
open Uniform2752.Reader.PM (Zeros)
open Uniform2752.Reader.Prep.Measure.Owner (At)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt Snapshot)
open Cache (Hot)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem GoodAt.observed {p : Place} {sk : SecretKey} {q : Hash} {z : Zeros p}
    {r : Snapshot p} {v s t : MachineState} {n : ℕ} {U : Prop}
    (path : GoodAt p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p z q) (Hot (d := height p) v) s t n)
    (real : r.Realized sk q) (ret : r.Returns v) (size : r.height = height p)
    (first : At _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.zeroExit (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focused p z q) s n) (upper : U)
    (cov : (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.endpoint p s t).Covered)
    (same : r.present = (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.endpoint p s t).present) :
    _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.observed p z q s U = some (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.endpoint p s t) := by
  rw [← size] at path
  have valid := path.valid real ret same
  rw [_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.focusedVector] at valid
  exact _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.checkedPrefix path.1 first upper cov valid

#print axioms GoodAt.observed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
