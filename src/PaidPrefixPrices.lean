import PaidPrefixRefresh
import PaidAbsolutePrices

/-! Apply the existing absolute-rate and conditional-price test to the
joint distribution of the salt answer and outside refresh at one visit.
The moment being bounded still belongs to the original shared table. -/

namespace Alias29.SignRetry.PaidLoop.Access
open scoped BigOperators
noncomputable section
set_option autoImplicit false

variable {S X A Ω : Type} (a : Access S X) (p : X → PaidLoop S A)
    (refresh : Nat → Nat → S → A → X → Ω → X)

/-- Present the joint draw in the format of `Prices.step`. Only the
single-visit fields are used. The same refreshed table determines both
the decision and the charge. -/
def joint (x : X) : PaidLoop S (A × Ω) where
  visit n k s z := (p (refresh n k s z.1 x z.2)).visit n k s z.1
  charge n k s z := (p (refresh n k s z.1 x z.2)).charge n k s z.1
  start := (p x).start
  setup := (p x).setup

variable [Fintype X] [Fintype A] [Fintype Ω] [Nonempty A] [Nonempty Ω]

/-- For the constant-continuation scenario, test both absolute rates
and all three conditional prices on the *refreshed* joint draw. They
need only hold for ready histories. The issue and retry quotes may
depend on the history. Both exhaustion exits have unit suffix price. -/
theorem of_prices {v : ℝ} (stop : 1 ≤ v) (moves : a.Moves p)
    (mean : ∀ n k s b, ∀ G : X → ℝ,
      (𝔼 x, 𝔼 o, G (refresh n k s b x o)) = 𝔼 x, G x)
    (free : ∀ n k s x, a.ready (n+1) (k+1) s x → ∀ b o,
      a.free (n+1) (k+1) s x (refresh n k s b x o))
    (rates : ∀ n k s x, a.ready (n+1) (k+1) s x →
      Rates (joint p refresh x).visit n k s .absolute)
    (cost : ∀ n k s x, a.ready (n+1) (k+1) s x →
      ∃ i r, (joint p refresh x).Prices n k s i r ∧ Fits i r v) :
    a.Bound p (fun _ _ _ => v) := by
  refine ⟨fun _ _ _ _ => stop, fun _ _ _ _ => stop, moves, ?_⟩
  apply a.resample p _ refresh mean free
  intro n k s x ready
  obtain ⟨i, r, quotes, fit⟩ := cost n k s x ready
  have step := quotes.step (rates n k s x ready) fit
  rw [stepPrice, ← Finset.univ_product_univ, Finset.expect_product] at step
  exact step

#print axioms of_prices
end
end Alias29.SignRetry.PaidLoop.Access
