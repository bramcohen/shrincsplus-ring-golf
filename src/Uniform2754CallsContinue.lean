import Uniform2754CallsStoppedBound
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Stage)
open Hypertree (State Instructions)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000

variable {H : Type} {addr : Layout} (d : Instructions H addr)
    (a : Answer) (s : Place) (h : State H) (j : ℕ)

def payment (future : State H → World → ℝ) (w : World) :=
  let v := visit addr (h.past j) s (d.task a s) w
  R^v.calls * match v.retry with
  | none => 1
  | some k => future (carried d a s (h.past j) k h j w) w

def successPart (w : World) :=
  let v := visit addr (h.past j) s (d.task a s) w
  if v.retry = none then R^v.calls else 0

theorem parts (future : State H → World → ℝ) (w : World) :
    payment d a s h j future w =
      successPart d a s h j w +
      stoppedPay d a s (h.past j) .owner h j (fun n b x => R^n * future b x) w +
      stoppedPay d a s (h.past j) .first h j (fun n b x => R^n * future b x) w +
      stoppedPay d a s (h.past j) .second h j (fun n b x => R^n * future b x) w +
      stoppedPay d a s (h.past j) .third h j (fun n b x => R^n * future b x) w := by
  simp only [payment,successPart,stoppedPay]
  cases (visit addr (h.past j) s (d.task a s) w).retry with
  | none => simp
  | some k => cases k <;> simp

theorem continueBound (z : World) (locality : ∀ k,LocalNext d a k)
    (future : State H → World → ℝ) (u : ℝ)
    (ih : ∀ b w,(𝔼 y, future b (mix addr (b.past (j+1)) w y)) ≤ u) :
    (𝔼 x, payment d a s h j future (mix addr (h.past j) z x)) ≤
    𝔼 x, payment d a s h j (fun _ _ => u) (mix addr (h.past j) z x) := by
  simp only [parts,expect_add_distrib]
  have one (k : Stage) := stopBound d a s k h j z (locality k) future u ih
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl (one .owner))
    (one .first)) (one .second)) (one .third)
#print axioms continueBound
end
end Uniform2754.Calls.Fixed
