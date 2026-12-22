import Uniform2754LightOriginHitSum
import Uniform2754LightMenuFold

/-! UNTESTED. All slots from two onward use the same pair of bases on
each side. The two exceptional slots are priced separately. -/
namespace Uniform2754.LightOriginFold
open Uniform2754.LightCost

private theorem lowTwo (f g : Nat → Nat) (same : ∀ s, 2 ≤ s → f s = g s)
    (zero : g 0 = 0) (one : g 1 = 0) (k : Nat) :
    sumTo f (k+1) = f 0 + (if k = 0 then 0 else f 1) + sumTo g (k+1) := by
  induction k with
  | zero => simp [sumTo, zero]
  | succ k ih =>
    cases k with
    | zero => simp [sumTo, zero, one]
    | succ j =>
      rw [sumTo, ih, show sumTo g (j+1+1+1) = sumTo g (j+1+1) + g (j+1+1) by rfl, same (j+1+1) (by omega)]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_assoc]

def sideFold (p : Nat → Nat → Nat) (hits : Nat → Nat) (W : Reader) (k : Nat) (h : Bool) :=
  let g := 3*h.toNat + 2
  let f := fun s => if s < 2 then 0 else hitSum hits W k s h
  sixSide p hits W k 0 h + (if k = 0 then 0 else sixSide p hits W k 1 h) +
    (menuFold (p g 0) (p g 1) f k).2

theorem sideFold_eq (p : Nat → Nat → Nat) (hits : Nat → Nat) (W : Reader) (k : Nat) (h : Bool) :
    sideFold p hits W k h = sumTo (fun s => sixSide p hits W k s h) (k+1) := by
  simp only [sideFold, menuFold_eq]
  symm
  apply lowTwo
  · intro s le
    simp only [sixSide_hitSum, Nat.min_eq_right le, if_neg (Nat.not_lt.mpr le)]
  · simp
  · simp

#print axioms sideFold_eq
end Uniform2754.LightOriginFold
