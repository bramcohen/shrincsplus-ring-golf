import Uniform2754ChainLateProofDefs

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
open Finset
noncomputable section

/-- The block-eight denominator, including the initial width normalization.
The numerator must separately bound the backward recurrence. -/
def directFee (k : Fin 3) (i : Fin 28) (amount : ℕ) : ℚ :=
  let n := i.val+1
  let unit : ℕ := (4096:ℕ)^n * (4 * (16*2025)^(n+1) * (2^72 * 2048^n))
  scale k i * (Load.unitCap k * ((amount:ℚ) / ((Event.width k:ℚ)^n * (unit:ℚ))))

def DirectAmountsFit (amount ticks : Fin 3 → Fin 28 → ℕ) : Prop :=
  ∀ k (i : Fin 28), 7 ≤ i.val+1 → directFee k i (amount k i) ≤ (ticks k i : ℚ)

instance (amount ticks : Fin 3 → Fin 28 → ℕ) : Decidable (DirectAmountsFit amount ticks) := by
  unfold DirectAmountsFit
  infer_instance

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows
