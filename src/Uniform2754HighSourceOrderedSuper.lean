import Uniform2754HighSourceOrderedMarkov
/-!
Sequential domination without any monotonicity (amine-s1), the form ruled after the check that the model's value-to-go is not monotone in the status.  DRAFT, UNTESTED (not built).  No `sorry`.

`ET_le_super`: if `V n` is a SUPERSOLUTION of the true recursion (`g ≤ V 0` and, at every history, the one-step true average of `V n` is at most `V (n+1)`), then the
`n`-step true expectation of `g` is at most `V n`.  No order on any state, no coupling: the model enters only through the one-step inequality, which for the ordered cells
is proved from the rate bounds `alpha_true ≤ alpha_model`, `beta_true ≤ beta_model` with the arrival taken as an adversary (`max (V c) (V b)`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section

theorem ET_le_super {H : Type} [Fintype H] (T : ℕ → H → H → ℚ) (hT0 : ∀ n h h', 0 ≤ T n h h')
    (g : H → ℚ) (V : ℕ → H → ℚ) (h0 : ∀ h, g h ≤ V 0 h)
    (hstep : ∀ n h, ∑ h', T n h h' * V n h' ≤ V (n + 1) h) :
    ∀ n h, ET T g n h ≤ V n h := by
  intro n
  induction n with
  | zero => intro h; exact h0 h
  | succ n ih =>
    intro h
    simp only [ET]
    exact le_trans (sum_le_sum fun h' _ => mul_le_mul_of_nonneg_left (ih h') (hT0 n h h')) (hstep n h)

#print axioms ET_le_super
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
