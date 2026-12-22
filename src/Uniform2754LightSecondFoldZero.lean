import Uniform2754ChainWarmProofTraceWildMath
import Uniform2754LightStageTwoFlag
import Uniform2754LightSecondClip

namespace WarmCore.Intake.Light.Stream
open Token

def secondAge (s : Setup) (q a b R k i g F G : Nat) :=
  accumulate (fun c =>
    Sparse.times (shortSecond s k i g c F G 0) fun _ =>
      a^c * ((1+2*R)^c * (a+b*R)^(q-(k+i+g+c)))) (q-(k+i+g)+1)

theorem secondAge_eq (s : Setup) (q a b R : Nat) :
    secondAge s q a b R = Sparse.fold (s.state 2) q a b R := by
  funext k i g F G
  unfold secondAge Sparse.fold
  rw [shortSecond_eq]
  apply Flow.accumulate_congr
  intro c
  cases c with
  | zero => simp [accumulate]
  | succ c =>
    rw [Nat.min_eq_right (by omega : 1 ≤ c+1)]
    simp [accumulate, state_two_flag, Sparse.times_eq]

#print axioms secondAge_eq
end WarmCore.Intake.Light.Stream
