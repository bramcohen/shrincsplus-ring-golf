import Uniform2754HighSourceOrderedEventOrdTransferLayer

/-! Every pending row depends only on pins strictly after its date. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
namespace RequestForest
open ForestMass ForestJoint PinFlow

theorem avoids_requests (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin)
    (E : ForestMass.Field) (t : ℕ) (x : RequestRow) {p : Pin} (hp : p.1 ≤ t) :
    Avoids p (requests R b P E t x) := by
  let f := branch R P E (labels R b P E 46) t
  have hb (y : Site) : Avoids p (f y) := by
    change Avoids p (arc R b P E (46-(t+1)) t y (step y false) *
      arc R b P E (46-(t+1)) t y (step y true))
    exact (avoids_past hp).mul (avoids_past hp)
  have hh (y : Site) (n : ℕ) : Avoids p (PinFlow.through (t,y) (f y) ^ n) := by
    induction n with
    | zero =>
      intro A hA
      simp [one_coeff,ne_empty_of_mem hA]
    | succ n ih =>
      rw [pow_succ]
      apply ih.mul
      intro A hA
      simp [PinFlow.through,hb y A hA]
  unfold requests
  apply Avoids.mul
  · intro A hA
    simp [C_coeff,ne_empty_of_mem hA]
  exact (avoids_product _ _ fun y _ => hb y).mul (avoids_product _ _ fun y _ => hh y _)

#print axioms avoids_requests
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
