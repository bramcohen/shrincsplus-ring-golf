import Uniform2754CallsCarried
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Failure Stage)
open Hypertree (State Instructions)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000

variable {H : Type} {addr : Layout} (d : Instructions H addr)
    (a : Answer) (s : Place) (k : Stage) (h : State H) (j : ℕ)

theorem stopBound (z : World) (locality : LocalNext d a k)
    (future : State H → World → ℝ) (u : ℝ)
    (ih : ∀ b w,(𝔼 y, future b (mix addr (b.past (j+1)) w y)) ≤ u) :
    (𝔼 x, stoppedPay d a s (h.past j) k h j
      (fun n b w => R^n * future b w) (mix addr (h.past j) z x)) ≤
    𝔼 x, stoppedPay d a s (h.past j) k h j
      (fun n _ _ => R^n * u) (mix addr (h.past j) z x) := by
  rw [stopRenew d a s (h.past j) k h j z locality]
  apply expect_le_expect
  intro x _
  let w := mix addr (h.past j) z x
  let b := carried d a s (h.past j) k h j w
  have e : b.past (j+1) = h.past j ++ [⟨s,k⟩] := State.append ..
  have bound := ih b w
  rw [e] at bound
  by_cases q : (visit addr (h.past j) s (d.task a s) (mix addr (h.past j) z x)).retry = some k
  · simp only [stoppedPay,if_pos q,←mul_expect]
    exact mul_le_mul_of_nonneg_left bound (pow_nonneg (zero_le_one.trans rate_one) _)
  simp only [stoppedPay,if_neg q,Fintype.expect_const,le_refl]
#print axioms stopBound
end
end Uniform2754.Calls.Fixed
