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
  (Ordered vectorAt Snapshot)
open Cache (Hot)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem GoodAt.observed {p : Place} {sk : SecretKey} {q : Hash} {z : Zeros p}
    {r : Snapshot p} {v s t : MachineState} {n : ℕ} {U : Prop}
    (path : GoodAt p (Ordered.focused p z q) (Hot (d := height p) v) s t n)
    (real : r.Realized sk q) (ret : r.Returns v) (size : r.height = height p)
    (first : At Ordered.zeroExit (Ordered.focused p z q) s n) (upper : U)
    (cov : (Ordered.endpoint p s t).Covered)
    (same : r.present = (Ordered.endpoint p s t).present) :
    Ordered.observed p z q s U = some (Ordered.endpoint p s t) := by
  rw [← size] at path
  have valid := path.valid real ret same
  rw [Ordered.focusedVector] at valid
  have eq := Ordered.resultAt p (h := Ordered.focused p z q) (b := s) (t := t) (n := n) path.1
  have ok : Ordered.Checked p (Ordered.focused p z q) s U (Ordered.allowed (vectorAt p z q)) n := by
    refine ⟨first,upper,?_,?_⟩ <;> rw [eq]
    · exact cov
    · exact valid
  exact (Ordered.checkedAt ok).trans (congrArg some eq)

#print axioms GoodAt.observed
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
