import Uniform2754CallsContinue
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Stage mode pick blocked used)
open Hypertree (Path State Instructions)
open Retry (Attempt Frame)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000

variable {H : Type} {addr : Layout} (d : Instructions H addr)
    (a : Answer) (s : Place) (h : State H) (j : ℕ)

theorem constantPay (w : World) (u : ℝ) :
    payment d a s h j (fun _ _ => u) w =
      (visit addr (h.past j) s (d.task a s) w).pay (fun _ => u) := by
  simp only [payment,Attempt.pay]
  cases (visit addr (h.past j) s (d.task a s) w).retry <;> rfl

theorem attached (t : Attempt Stage) (next : Stage → H) (u : ℝ) :
    (h.attach j s next t).pay (fun _ => u) = t.pay (fun _ => u) := by
  unfold Attempt.pay State.attach
  cases t.retry <;> rfl

theorem trial (z : World) (u : ℝ) (e : pick d.mark a = some s)
    (clean : ¬blocked (h.past j) s) :
    (𝔼 x, payment d a s h j (fun _ _ => u) (mix addr (h.past j) z x)) =
      𝔼 p, ((conditioned (h.past j) z d).play j h a p).pay (fun _ => u) := by
  rw [ex_prod,ex_prod]
  apply expect_congr rfl
  intro t _
  let v := prepare addr (h.past j) s z (d.task a s)
  let f := fun y => (v.attempt (decide (used (h.past j) s)) t y).pay (fun _ => u)
  refine Eq.trans (b:=𝔼 y, f y) ?_ ?_
  · refine Eq.trans ?_ (path_law s f)
    refine expect_congr rfl fun x _ => ?_
    rw [constantPay]
    exact (congrArg (fun r : Attempt Stage => r.pay (fun _ => u))
      (agreed addr (h.past j) s z (d.task a s) clean (t,x))).symm
  apply expect_congr rfl
  intro y _
  simp only [Instructions.play,conditioned,e,attached]
  rfl
#print axioms trial
end
end Uniform2754.Calls.Fixed
