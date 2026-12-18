import Uniform2754CallsRetained
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Failure Stage width)
open Hypertree (Path VisitData State Instructions)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000

variable {H : Type} {addr : Layout} (d : Instructions H addr)
    (a : Answer) (s : Place) (fs : List Failure) (k : Stage)

-- A continuation cannot depend on fresh entries after the stop.
def LocalNext : Prop :=
  ∀ t x y, samePrefix k x y → d.next a t x k = d.next a t y k

def carried (h : State H) (j : ℕ) (z : World) :=
  h.record j s k (d.next a (view addr fs s z.1) (path s z.2) k)

theorem retainedState (h : State H) (j : ℕ) (z x : World)
    (locality : LocalNext d a k) :
    carried d a s fs k h j (mix addr (fs ++ [⟨s,k⟩]) z x) = carried d a s fs k h j z := by
  unfold carried
  rw [keepView,locality _ _ _ (keepPath addr fs s k z x)]

def stoppedPay (h : State H) (j : ℕ) (reward : ℕ → State H → World → ℝ) (w : World) :=
  let v := visit addr fs s (d.task a s) w
  if v.retry = some k then reward v.calls (carried d a s fs k h j w) w else 0

theorem stopRenew (h : State H) (j : ℕ) (z : World)
    (locality : LocalNext d a k) (reward : ℕ → State H → World → ℝ) :
    (𝔼 x, stoppedPay d a s fs k h j reward (mix addr fs z x)) =
    𝔼 x, 𝔼 y,
      let w := mix addr fs z x
      let v := visit addr fs s (d.task a s) w
      if v.retry = some k then reward v.calls (carried d a s fs k h j w)
        (mix addr (fs ++ [⟨s,k⟩]) w y) else 0 := by
  rw [renew addr fs ⟨s,k⟩ z (stoppedPay d a s fs k h j reward)]
  apply expect_congr rfl
  intro x _
  apply expect_congr rfl
  intro y _
  dsimp only [stoppedPay]
  simp only [retainedIff,retainedState d a s fs k h j _ y locality]
  split
  · next e => rw [retained addr fs s k _ y _ e]
  · rfl

#print axioms stopRenew
end
end Uniform2754.Calls.Fixed
