import Uniform2754LightSixAmount

/-! UNTESTED. Split the ordinary term of `sixAmount` from the wild multiplicity. `sixTerm_eq` shows the guarded term is just
`(ord + wild) * fee` (the guard only avoids a product with zero), `sumTo_add` is additivity of `sumTo`, and
`sixAmount_split` writes `sixAmount q ord wild fee` as the amount with the wild count removed plus the amount with only the wild
count. So a sparse known support of the ordinary rows (for example stage one, from the sparse initial state) only has to be
used in the first summand, and the wild summand is shared across stages. No `sorry`. -/
namespace Uniform2754.LightSixAmount
open Uniform2754.LightCost

theorem sixTerm_eq (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (k x y z a b t : Nat) :
    sixTerm ord wild fee k x y z a b t = (ord k x y z a b t + wild k) * fee k x y z a b t := by
  unfold sixTerm
  by_cases h : ord k x y z a b t + wild k = 0
  · simp [h]
  · simp
    intro h1 h2
    omega

theorem sumTo_add (f g : Nat → Nat) (n : Nat) : sumTo (fun i => f i + g i) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]
    omega

theorem sixAmount_split (q : Nat) (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    sixAmount q ord wild fee =
      sixAmount q ord (fun _ => 0) fee + sixAmount q (fun _ _ _ _ _ _ _ => 0) wild fee := by
  simp only [sixAmount, sixTerm_eq, Nat.add_mul, sumTo_add, Nat.add_zero, Nat.zero_add, Nat.zero_mul]

#print axioms sixTerm_eq
#print axioms sumTo_add
#print axioms sixAmount_split
end Uniform2754.LightSixAmount
