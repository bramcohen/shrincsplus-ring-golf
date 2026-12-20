import Uniform2754ChainWarmProofTraceShadowFold

/-!
UNTESTED draft (not built by the author). Build after `...TraceShadowFold`.

`Intake.dot l W A = sum_{n<=l} sum_{t<=n} W n t * A n t` (the dot product of a price row
with the fee cube) is monotone in the first sheet `W`.  Applied to the output of `Intake.entries`
it combines with `ShadowSample.entries_mono`.  The `Packet.fee` rescale on top of it is not
touched here.
-/

namespace WarmCore.Intake.Light

open WarmCore.Token WarmCore.Intake

theorem dot_mono (l : Nat) (W W' A : Sheet)
    (hW : ∀ n t, W n t ≤ W' n t) :
    dot l W A ≤ dot l W' A := by
  unfold dot
  rw [accumulate_eq_sum, accumulate_eq_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [accumulate_eq_sum, accumulate_eq_sum]
  apply Finset.sum_le_sum
  intro t _
  exact Nat.mul_le_mul (hW n t) (Nat.le_refl _)

#print axioms dot_mono

end WarmCore.Intake.Light
