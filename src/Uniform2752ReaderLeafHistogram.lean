import Uniform2752ReaderKeySlice
import Uniform2752ReaderPreparation

/-! Define leaf weights directly from the old population. The key
representation is exactly the law of the projected observations. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open Uniform2752.Reader.Prep
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {I J Z K : Type} [Fintype Z] [DecidableEq Z] [Fintype J] [Fintype I]
    (L : I × J → Type) [∀ i, Fintype (L i)]
    (loc : ∀ i j, L (i,j) → Z) (key : Z → K)

def histogram : Leaves K Z where
  p z := umean J (fun j => massAt L loc j z)
  p_nn _ := umean_nonneg fun _ => umean_nonneg fun _ => umean_nonneg fun _ => by split <;> simp
  key := key

variable [Nonempty I] [Nonempty J] [∀ i, Nonempty (L i)]

theorem histogram_freq (z : Z) :
    Pr[= z | jointSample L loc] = ENNReal.ofReal ((histogram L loc key).p z : ℝ) :=
  joint_atom_law L loc z

theorem histogram_rep [DecidableEq K] (p : ProbComp K)
    (law : ∀ k, Pr[= k | p] = Pr[= k | jointSample L (fun i j c => key (loc i j c))]) :
    (histogram L loc key).Represents p := by
  intro k
  have eq : Pr[= k | key <$> jointSample L loc] =
      Pr[= k | jointSample L (fun i j c => key (loc i j c))] := by
    rw [← atom_mean, ← atom_mean]
    simp only [jointSample, sampleAt, expectedValue_map, expectedValue_bind]
  rw [law, ← eq, probOutput_map_eq_tsum_ite, tsum_fintype, Leaves.mass, Rat.cast_sum,
    ENNReal.ofReal_sum_of_nonneg (fun z _ =>
      Rat.cast_nonneg.mpr ((histogram L loc key).p_nn z)), sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : key z = k
  · rw [histogram_freq L loc key]
    simp [h, histogram]
  · simp [histogram,h,Ne.symm h]

end
end Uniform2752.Machine.Completion
