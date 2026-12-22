import Uniform2754LightLastPrefixCap
import Uniform2754LightTraceLateCap

/-! UNTESTED. The stage seven prefix and suffix caps with finite inputs, fed to `traceSum_late_le`: `stripCell` through `prefixSum_le_cap` and `bareCell`
through `bareLast_le_cap`. The suffix is skipped when the wild count vanishes, because `traceSum_late_le` asks for its data only for a nonzero wild. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. Stage seven `stripCell` from local product ceilings on the finite labels. -/
theorem stripCell_seven_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x : Nat) (V F : Labels) (cap : Nat)
    (hlab : ∀ y z a c e, LastDomain q k x y z a c e → d.ordinary 7 x y z a c e + d.wild 7 ≠ 0 → d.first x y z a c e ≠ 0 →
      d.ordinary 7 x y z a c e + d.wild 7 ≤ V y z a c e ∧ d.first x y z a c e ≤ F y z a c e)
    (hcap : bareLast q k x (fun y z a c e => V y z a c e * F y z a c e) ≤ cap) : stripCell q i k d 7 x ≤ cap := by
  unfold stripCell
  rw [if_pos rfl]
  exact prefixSum_le_cap q k x _ _ _ V F cap hlab hcap

/-- UNTESTED. Stage seven `bareCell` from fee ceilings on the finite labels. -/
theorem bareCell_seven_le (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x : Nat) (ceil : Labels) (cap : Nat)
    (h : ∀ y z a c e, LastDomain q k x y z a c e → d.first x y z a c e ≤ ceil y z a c e)
    (hcap : bareLast q k x ceil ≤ cap) : bareCell q i k d 7 x ≤ cap := by
  unfold bareCell
  rw [if_pos rfl]
  exact bareLast_le_cap q k x _ ceil cap h hcap

#print axioms stripCell_seven_le
#print axioms bareCell_seven_le
end Uniform2754.LightNumericBill
