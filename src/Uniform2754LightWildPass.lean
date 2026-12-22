import Uniform2754LightWildScale

/-! UNTESTED. The whole Horner recurrence commutes with an external
multiplicity. This also covers the single-term fallback. -/
namespace Uniform2754.LightPriceDigits
open Uniform2754.LightBillFold

private theorem hornerScale (r scale : Nat) (f g : Nat → Nat)
    (eq : ∀ n, f n = r * g n) (j : Nat) :
    accumulate scale f j = r * accumulate scale g j := by
  induction j with
  | zero => exact eq 0
  | succ j ih =>
    rw [accumulate, accumulate scale g, ih, eq (j+1), Nat.mul_assoc, Nat.mul_add]

theorem splitPass_scale (r D R q k x y a c : Nat) (p T U : Nat → Nat → Nat) (K : Lanes)
    (eq : ∀ n e, T n e = r * U n e) :
    splitPass D R q k x y a c p T K = r * splitPass D R q k x y a c p U K := by
  let f (V : Nat → Nat → Nat) (n : Nat) :=
    let j := min y (q-x-(k+n))
    splitPrice q k x n j p (V n) (K n) a (if j = 0 then 0 else c)
  have same (n : Nat) : f T n = r * f U n :=
    splitPrice_scale r q k x n _ p (T n) (U n) (K n) a _ (eq n)
  change (if k+x ≤ q then bill D R q k x (f T) else D^q * R^(q-k) * f T 0) =
    r * (if k+x ≤ q then bill D R q k x (f U) else D^q * R^(q-k) * f U 0)
  by_cases h : k+x ≤ q
  · rw [if_pos h, if_pos h, bill, bill, hornerScale r (D*R) (f T) (f U) same]
    ac_rfl
  · rw [if_neg h, if_neg h, same 0]
    ac_rfl

#print axioms splitPass_scale
end Uniform2754.LightPriceDigits
