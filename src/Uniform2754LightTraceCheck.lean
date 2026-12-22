import Uniform2754LightTraceSum

/-! UNTESTED. Use the sparse initial digit and the clipped tail with
the same live price checks. Each stage total can be certified separately. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightPriceDigits WarmCore.Intake.Light

namespace JointStrip

def priceCheck (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) :=
  (List.range (q+1-k)).all fun x =>
    liveFullFixed (fixedWidth i) q k x (d.base 0) d.last (d.tag 0) d.base d.stock
      (fun b => d.counts b x) d.lanes d.tag d.slots d.extra d.hits

def traceCheck (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) (s : Strips) :=
  d.priceCheck q i k &&
    ((List.range 7).all fun j => decide (s (j+1) i k = traceSum q i k (d.inputs k) (j+1)))

theorem traceCheck_eq {z : Setup} (r : TraceRows z)
    (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) (s : Strips)
    (eq : d.ordinary = r.ordinary k) :
    d.traceCheck q i k s = d.check q i k s := by
  have same (b : Nat) : traceSum q i k (d.inputs k) b = stripSum q i k (d.inputs k) b :=
    traceSum_eq r q i k (d.inputs k) eq b
  simp only [traceCheck, priceCheck, JointStrip.check, checkStrips, same]

theorem traceCheck_of_parts (d : JointStrip) (q : Nat) (i : Fin 3) (k : Nat) (s : Strips)
    (prices : d.priceCheck q i k = true)
    (totals : ∀ b, 1 ≤ b → b ≤ 7 → s b i k = traceSum q i k (d.inputs k) b) :
    d.traceCheck q i k s = true := by
  simp only [traceCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨prices, fun j hj => totals (j+1) (by omega) (by omega)⟩

#print axioms traceCheck_eq
#print axioms traceCheck_of_parts
end JointStrip
end Uniform2754.LightNumericBill
