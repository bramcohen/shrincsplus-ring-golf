import Uniform2754LightSixAmount

/-! UNTESTED. Support pruning for the nested stage-six sums. `sumTo_trunc` drops the vanishing tail of a `sumTo`
(the sum over `n` equals the sum over `m` when the terms in between are zero), `sumTo_trunc_of_le` is the same with a
bound that is already large, and `sixTerm_zero` says a cell with no ordinary count and no wild count contributes nothing,
so a known q = 3 support can cut each level to its first nonzero cells without changing `sixAmount`. No `sorry`. -/
namespace Uniform2754.LightSixAmount
open Uniform2754.LightCost

theorem sumTo_trunc (f : Nat → Nat) (m n : Nat) (h : m ≤ n)
    (hz : ∀ j, m ≤ j → j < n → f j = 0) : sumTo f n = sumTo f m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    by_cases hm : m ≤ n
    · rw [sumTo_succ, hz n hm (Nat.lt_succ_self n), Nat.add_zero]
      exact ih hm (fun j hj hjn => hz j hj (by omega))
    · have : m = n + 1 := by omega
      subst this
      rfl

theorem sumTo_trunc_of_le (f : Nat → Nat) (m n : Nat) (h : m ≤ n)
    (hz : ∀ j, m ≤ j → f j = 0) : sumTo f n = sumTo f m :=
  sumTo_trunc f m n h (fun j hj _ => hz j hj)

theorem sixTerm_zero (ord : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (wild : Nat → Nat)
    (fee : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (k x y z a b t : Nat)
    (ho : ord k x y z a b t = 0) (hw : wild k = 0) : sixTerm ord wild fee k x y z a b t = 0 := by
  unfold sixTerm
  rw [ho, hw]
  rfl

#print axioms sumTo_trunc
#print axioms sixTerm_zero
end Uniform2754.LightSixAmount
