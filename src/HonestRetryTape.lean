import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs

/-! A finite uniform tape for the signer's three-way retry loop.
Each visit sees one new sample. The state can retain an arbitrary history.
A skip consumes fuel, a retry also consumes a rejection slot. -/

namespace Alias29.SignRetry
open scoped BigOperators
variable {S A : Type}

inductive Decision (S : Type) where
  | issue
  | skip (next : S)
  | retry (next : S)

/-- The first two arguments are the counters after subtracting one.
This allows the decision to depend on both remaining budgets. -/
abbrev Visit (S A : Type) := Nat → Nat → S → A → Decision S

def exhausted (visit : Visit S A) : (n : Nat) → Nat → S → (Fin n → A) → Bool
  | 0, _, _, _ => true
  | _ + 1, 0, _, _ => true
  | n + 1, k + 1, s, tape =>
    match visit n k s (tape 0) with
    | .issue => false
    | .skip t => exhausted visit n (k+1) t (fun i => tape i.succ)
    | .retry t => exhausted visit n k t (fun i => tape i.succ)

variable [Fintype A] (visit : Visit S A)

noncomputable def failure (n k : Nat) (s : S) : ℚ :=
  𝔼 tape : Fin n → A, if exhausted visit n k s tape then (1 : ℚ) else 0

theorem zero_attempts (k : Nat) (s : S) : failure visit 0 k s = 1 := by
  simp [failure, exhausted]

theorem zero_slots [Nonempty A] (n : Nat) (s : S) : failure visit n 0 s = 1 := by
  cases n <;> simp [failure, exhausted]

/-- Split only the fresh tape head. Each suffix still has the full uniform
law, even when its starting state depends on the observed head. -/
theorem split_head (n k : Nat) (s : S) :
    failure visit (n+1) (k+1) s = 𝔼 a,
      match visit n k s a with
      | .issue => 0
      | .skip t => failure visit n (k+1) t
      | .retry t => failure visit n k t := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => A)
  let f (tape : Fin (n+1) → A) : ℚ := if exhausted visit (n+1) (k+1) s tape then 1 else 0
  have eq := Fintype.expect_equiv e (f ∘ e) f (fun _ => rfl)
  change (𝔼 tape, f tape) = _
  rw [← eq, ← Finset.univ_product_univ, Finset.expect_product]
  apply Finset.expect_congr rfl
  intro a _
  simp only [Function.comp_apply, f, exhausted, e, Fin.consEquiv, Equiv.coe_fn_mk,
    Fin.cons_zero, Fin.cons_succ]
  cases visit n k s a <;> simp [failure]

#print axioms zero_attempts
#print axioms zero_slots
#print axioms split_head
end Alias29.SignRetry
