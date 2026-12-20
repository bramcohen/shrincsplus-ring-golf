import Uniform2754IncompleteTerminalCurve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteRows (Roots lowerNode upperNode)
variable {r d j : ℕ}

/-- A product of j late first-position prices at the actual degree,
versus a single rounded root for all j positions at a stored node. -/
def factor (R : Roots) (r d j e : ℕ) : ℚ≥0 :=
  if e = 0 then R.up r ((1 / 2^d)^(r-1)) ^ j
  else R.up 8 (1 / 2^(d*j*e))

structure Checks (R : Roots) : Prop where
  unit : ∀ r, 2 ≤ r → r ≤ 28 → R.up r 1 = 1
  chord : ∀ r, 2 ≤ r → r ≤ 28 → ∀ d, 1 ≤ d → d ≤ 4 →
    ∀ j, 1 ≤ j → j ≤ r → Curve r (factor R r d j)

theorem unitCurve (r : ℕ) (f : ℕ → ℚ≥0) (z : f 0 = 1)
    (other : ∀ e, e ≠ 0 → 1 ≤ f e) : Curve r f := by
  unfold Curve
  rw [z]
  split
  · exact other 4 (by decide)
  dsimp only
  rw [one_pow]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (other _ (by unfold lowerNode; split_ifs <;> decide)))
    (one_le_pow₀ (other _ (by unfold upperNode; split_ifs <;> decide)))

theorem factorCurve {R : Roots} (c : Checks R) (ne : r ≠ 1) (hi : r ≤ 28)
    (hd : d ≤ 4) (hj : j ≤ r) : Curve r (factor R r d j) := by
  by_cases z : j = 0 ∨ d = 0
  · apply unitCurve
    · rcases z with rfl | rfl
      · simp [factor]
      by_cases h : j = 0
      · simp [factor,h]
      simp [factor,c.unit r (by omega) hi]
    intro e he
    have h : (1:ℚ≥0) ≤ R.up 8 1 := by
      apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
      rw [one_pow]
      exact R.sound 8 1 (by decide)
    rcases z with rfl | rfl <;> simpa [factor,he] using h
  exact c.chord r (by omega) hi d (by omega) hd j (by omega) hj

#print axioms factorCurve
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
