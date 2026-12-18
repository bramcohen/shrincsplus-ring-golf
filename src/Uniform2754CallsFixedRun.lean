import Uniform2754CallsFixedFrame
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer Place)
open Digest (Stage)
open Hypertree (State Instructions)
open Sharp (U)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 20480
set_option maxRecDepth 12000

variable {H : Type} {addr : Layout} (d : ℕ → ℕ → State H → Instructions H addr)

def fixedRun : ℕ → ℕ → State H → World → ℝ
  | 0, _, _, _ => 1
  | n+1, j, h, w => if j < 26 then
      R * (𝔼 a,frameValue (d n j h) h j (fixedRun n j h) (fixedRun n (j+1)) a w)
    else 1

theorem fixedBound (locality : ∀ n j h a k,LocalNext (d n j h) a k)
    (n j : ℕ) (hj : j ≤ 26) (h : State H) (z : World) :
    (𝔼 x,fixedRun d n j h (mix addr (h.past j) z x)) ≤ (U j : ℝ) := by
  induction n generalizing j h z with
  | zero =>
    simpa only [fixedRun,Fintype.expect_const,Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (Sharp.bound.1 j hj)
  | succ n ih =>
    by_cases lt : j < 26
    · let p := conditioned (h.past j) z (d n j h)
      have hu : 0 ≤ U (j+1) := zero_le_one.trans (Sharp.bound.1 _ lt)
      have law := (p.plan j h).assemble lt (h.length j)
        (fun _ _ e => p.fresh j h e hu) (fun _ e => p.old j h e hu)
      have bound := law.bound lt (v:=fun _ => (U j : ℝ)) (u:=fun _ => (U (j+1) : ℝ))
        (fun _ => le_rfl) (fun _ => le_rfl)
      simp only [fixedRun,if_pos lt,←mul_expect]
      apply le_trans _ bound
      apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans rate_one)
      rw [expect_comm,ex_prod]
      refine expect_le_expect fun a _ => ?_
      exact frameBound (d n j h) h j a z (locality n j h a) _ _ _ _
        (ih j hj h z) (ih (j+1) lt)
    simpa only [fixedRun,if_neg lt,Fintype.expect_const,Rat.cast_one] using
      (Rat.cast_le (K := ℝ)).mpr (Sharp.bound.1 j hj)
#print axioms fixedBound
end
end Uniform2754.Calls.Fixed
