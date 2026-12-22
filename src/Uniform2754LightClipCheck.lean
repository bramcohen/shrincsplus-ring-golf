import Uniform2754LightClippedSum
import Uniform2754LightTraceRows

/-! UNTESTED. Keep the live price checks unchanged. The stream clip
justifies the shorter prefix evaluation without a new witness. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightPriceDigits

namespace JointStrip

def clippedCheck (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) (s : Strips) :=
  ((List.range (q+1-k)).all fun x =>
    liveFullFixed (fixedWidth i) q k x (d.base 0) d.last (d.tag 0) d.base d.stock
      (fun b => d.counts b x) d.lanes d.tag d.slots d.extra d.hits) &&
  ((List.range 7).all fun j => decide (s (j+1) i k = clippedSum q i k (d.inputs k) (j+1)))

theorem clippedCheck_eq (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) (s : Strips)
    (zero : ∀ b, 1 < b → ∀ x, 9 < k+x → d.ordinary b x = fun _ _ _ _ _ => 0) :
    d.clippedCheck q i k s = d.check q i k s := by
  have same (b : Nat) :
      clippedSum q i k (d.inputs k) b = stripSum q i k (d.inputs k) b :=
    clippedSum_eq q i k (d.inputs k) b (zero b)
  simp only [clippedCheck, JointStrip.check, checkStrips, same]

theorem clippedCheck_trace {z : WarmCore.Intake.Light.Setup} (r : TraceRows z)
    (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) (s : Strips)
    (eq : d.ordinary = r.ordinary k) :
    d.clippedCheck q i k s = d.check q i k s := by
  apply clippedCheck_eq
  intro b hb x hx
  rw [eq, TraceRows.ordinary, if_pos (And.intro hb hx)]

#print axioms clippedCheck_trace
end JointStrip
end Uniform2754.LightNumericBill
