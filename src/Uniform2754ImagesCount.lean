import Uniform2754ImagesFrames
namespace Uniform2754.Calls.Fixed
open Alias29.U2754.Digest (Answer)
open Hypertree (Instructions State)
open Finset BigOperators ShrincsGolfCandidate.Match
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

private theorem split {B : Type} [Fintype B] (n : ℕ)
    (F : (Fin (n+1) → B) → ℝ) :
    (𝔼 r, F r) = 𝔼 b, 𝔼 t : Fin n → B, F (Fin.cons b t) := by
  rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n+1) => B),ex_prod]
  rfl

variable {H : Type} {addr : Layout} (d : ℕ → ℕ → State H → Instructions H addr)

theorem count_law (n j : ℕ) (h : State H) (w : World) :
    (𝔼 f,R ^ calls d n f j h w) = fixedRun d n j h w := by
  induction n generalizing j h w with
  | zero => simp [calls,fixedRun,Fintype.expect_const]
  | succ n ih =>
    by_cases c : j < 26
    · rw [split]
      simp only [calls,fixedRun,if_pos c,Fin.tail_cons,Fin.cons_zero,pow_add,pow_one,
        ← mul_expect]
      apply congrArg (R * ·)
      apply expect_congr rfl
      intro a _
      have e := stepAverage (d n j h) h j (fun t => calls d n t j h)
        (fun t => calls d n t (j+1)) a w
      simp only [ih] at e
      exact e
    · simp [calls,fixedRun,c,Fintype.expect_const]
#print axioms count_law
end
end Uniform2754.Calls.Fixed
