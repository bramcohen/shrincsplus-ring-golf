import Uniform2754LightBarePassCap
import Uniform2754LightSplitPassCap
import Uniform2754LightClippedSum

/-! UNTESTED. The two pass level bounds consumed by the high and low parts of the clipped trace certificate for the stages below seven:
`stripCell` through `splitPrefix` and `bareCell` through `barePrefix`. Stage seven stays separate and uses no pass bound. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. The low part, `stripCell` for `b < 7`, from `splitPass` ceilings. -/
theorem stripCell_le_cap (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b x : Nat) (hb : b < 7)
    (ceil : Nat → Nat → Nat → Nat) (cap : Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      splitPass (fixedRate i b) (fixedRadix16 b) q k x y a c (d.menu b)
        (pooledDigit q k x (d.ordinary b x) (d.wild b) (d.counts b x) y a c) (d.lanes b) ≤ ceil y a c)
    (hcap : retainedSum q k x ceil ≤ cap) : stripCell q i k d b x ≤ cap := by
  unfold stripCell
  rw [if_neg (by omega)]
  exact splitPrefix_le_cap _ _ q k x _ _ _ _ _ ceil cap h hcap

/-- UNTESTED. The high part, `bareCell` for `b < 7`, from `splitPass` ceilings on the bare digits. -/
theorem bareCell_le_cap (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b x : Nat) (hb : b < 7)
    (ceil : Nat → Nat → Nat → Nat) (cap : Nat)
    (h : ∀ y, y < q+1-k-x → ∀ a, a < (if x == 0 then 1 else 2) → ∀ c, c < (if y == 0 then 1 else 2) →
      splitPass (fixedRate i b) (fixedRadix16 b) q k x y a c (d.menu b)
        (bareDigit q k x (d.counts b x) y c) (d.lanes b) ≤ ceil y a c)
    (hcap : retainedSum q k x ceil ≤ cap) : bareCell q i k d b x ≤ cap := by
  unfold bareCell
  rw [if_neg (by omega)]
  exact barePrefix_le_cap _ _ q k x _ _ _ ceil cap h hcap

#print axioms stripCell_le_cap
#print axioms bareCell_le_cap

end Uniform2754.LightNumericBill
