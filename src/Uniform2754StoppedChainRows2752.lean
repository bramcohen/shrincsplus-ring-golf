import Mathlib.Data.Nat.Basic

/-! Shared order comparison on live continuation rows. See StoppedChainRows2752.md. -/
namespace Uniform2754.StoppedChain
set_option autoImplicit false

/-- The order comparison only needs to hold on live calls. A stopped
payment can be included as a constant in a row. -/
theorem row_bound {X α : Type} [Preorder α] (live : Nat → X → Prop)
    (actual allowance : Nat → X → α) (row : Nat → X → (X → α) → α)
    (stop : ∀ x, live 0 x → actual 0 x ≤ allowance 0 x)
    (unfoldCall : ∀ n x, live (n+1) x →
      actual (n+1) x ≤ row n x (actual n))
    (transport : ∀ n x, live (n+1) x → ∀ f g : X → α,
      (∀ y, live n y → f y ≤ g y) → row n x f ≤ row n x g)
    (fee : ∀ n x, live (n+1) x →
      row n x (allowance n) ≤ allowance (n+1) x) :
    ∀ n x, live n x → actual n x ≤ allowance n x := by
  intro n
  induction n with
  | zero => exact stop
  | succ n ih =>
    intro x hx
    exact (unfoldCall n x hx).trans ((transport n x hx _ _ ih).trans (fee n x hx))

#print axioms row_bound
end Uniform2754.StoppedChain
