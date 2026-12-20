import Uniform2754ChainWarmProofTraceShadowRound
import Uniform2754ChainWarmProofTraceShadowCollect

namespace WarmCore.Intake.Shadow.RoundedTrace

variable {σ τ : Type} {size : σ → ℕ} {rows : ℕ → (x : σ) → Row σ size x}
    {q : ℕ} {L : ℚ} {start : σ → ℚ}

def mask (T : RoundedTrace rows τ q L start) (keep : σ → Prop) [DecidablePred keep]
    (R : ℕ → (x : σ) → Row σ size x)
    (on : ∀ n x, keep x → R n x = rows n x)
    (off : ∀ n x, ¬ keep x → R n x = Row.empty size x)
    (hz : ∀ n x, ¬ keep x → T.state (n+1) x = 0) :
    RoundedTrace R τ q L start where
  state := T.state
  sample := T.sample
  age := T.age
  cube := fun n x => if keep x then T.cube n x else
    ⟨0,(T.cube n x).src,fun _ => 0,fun _ => le_rfl⟩
  factor := by
    intro n x W
    split
    next h => rw [on n x h, T.factor]
    next h => rw [off n x h, Row.apply_empty]; simp [LinearRow.eval]
  ageGap := T.ageGap
  retained := T.retained
  initial := T.initial
  zero := T.zero
  ceilSample := T.ceilSample
  nonneg := T.nonneg
  ceilFee := by
    intro n x
    split
    · exact T.ceilFee n x
    next h => rw [hz n x h]; simp [LinearRow.eval]

#print axioms mask
end WarmCore.Intake.Shadow.RoundedTrace
