import Uniform2752ReaderImageLaw
import RootEarlyDraw

/-! The normalized base law also reduces to atom masses. The output
type may contain unrestricted coin streams. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW OracleComp OracleComp.EvalDist
open Short2755.Primary.RootGame.Counter92 (uniform uniformMean)
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {A I J : Type} [Fintype I] [Nonempty I]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (b : ∀ i j, L (i,j) → A)

def sampleAt (j : J) : ProbComp A :=
  uniform I >>= fun i => b i j <$> uniform (L (i,j))

theorem sampleAt_mean (j : J) (f : A → ℚ) (nn : ∀ a, 0 ≤ f a) :
    expectedValue (sampleAt L b j) (fun a => ENNReal.ofReal (f a : ℝ)) =
      ENNReal.ofReal (umean I (fun i => umean (L (i,j)) (fun c => f (b i j c))) : ℝ) := by
  rw [sampleAt, expectedValue_bind, ← uniformMean _ (fun _ => umean_nonneg fun _ => nn _)]
  apply congrArg (expectedValue (uniform I))
  funext i
  rw [expectedValue_map]
  exact uniformMean (fun c => f (b i j c)) (fun _ => nn _)

theorem places_atoms [DecidableEq A] (p : ProbComp A) :
    Places L b p ↔ ∀ j t, Pr[= t | p] = ENNReal.ofReal (massAt L b j t : ℝ) := by
  constructor
  · intro h j t
    rw [← atom_mean]
    exact h j (fun a => if a = t then 1 else 0) (fun _ => by split <;> simp)
  · intro h j f nn
    have eq (t : A) : Pr[= t | p] = Pr[= t | sampleAt L b j] := by
      rw [h, ← atom_mean (sampleAt L b j)]
      exact (sampleAt_mean L b j (fun a => if a = t then 1 else 0)
        (fun _ => by split <;> simp)).symm
    rw [← sampleAt_mean L b j f nn, expectedValue_def, expectedValue_def]
    exact tsum_congr fun a => by rw [eq a]

end
end Uniform2752.Machine.Completion
