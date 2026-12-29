import Uniform2752ReaderLift
import ReaderReplica2752

/-! Test the physical draw on installed atoms only. No distributional
assumption on the words discarded by installation is needed. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW OracleComp OracleComp.EvalDist Finset
open Uniform2754.Compiler Uniform2754.Compiler.Tape ReaderService.Panel
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {A B I J : Type} [Fintype I] [DecidableEq B]
    (L : I × J → Type) [∀ i, Fintype (L i)]

def massAt (x : ∀ i j, L (i,j) → B) (j : J) (t : B) : ℚ :=
  umean I fun i => umean (L (i,j)) fun c => if x i j c = t then 1 else 0

private theorem expand (x : ∀ i j, L (i,j) → B) (j : J) (s : Finset B)
    (mem : ∀ i c, x i j c ∈ s) (f : B → ℚ) :
    umean I (fun i => umean (L (i,j)) (fun c => f (x i j c))) =
      ∑ t ∈ s, massAt L x j t * f t := by
  unfold massAt
  simp_rw [← umean_mul_right]
  rw [← umean_sum]
  refine umean_congr fun i => ?_
  rw [← umean_sum]
  exact umean_congr fun c => by simp [ite_mul, mem i c]

variable (b : ∀ i j, L (i,j) → A) {p : ProbComp A}
    (install : J → A → B) (z : ∀ i j, L (i,j) → B)

theorem image_law (source : Places L b p)
    (physical : ∀ j t, Pr[= t | install j <$> p] = ENNReal.ofReal (massAt L z j t : ℝ)) :
    PreservesInstalled L b install z := by
  intro j f _
  let x := fun i k c => install k (b i k c)
  have eq (t : B) : massAt L x j t = massAt L z j t := by
    have nn (v : ∀ i j, L (i,j) → B) : 0 ≤ massAt L v j t :=
      umean_nonneg fun _ => umean_nonneg fun _ => by split <;> simp
    have law := physical j t
    rw [← atom_mean, expectedValue_map] at law
    have e : ENNReal.ofReal (massAt L x j t : ℝ) = ENNReal.ofReal (massAt L z j t : ℝ) :=
      (source j (fun a => if install j a = t then 1 else 0)
        (fun _ => by split <;> simp)).symm.trans law
    have h := congrArg ENNReal.toReal e
    rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (nn x)),
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (nn z))] at h
    exact_mod_cast h
  let support := fun v : ∀ i j, L (i,j) → B =>
    univ.biUnion fun i => univ.image (v i j)
  have mem (v : ∀ i j, L (i,j) → B) (i c) : v i j c ∈ support v :=
    mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ (mem_univ c)⟩
  let s := support z ∪ support x
  refine (expand L z j s (fun i c => mem_union_left _ (mem z i c)) f).trans ?_
  refine Eq.trans ?_ (expand L x j s (fun i c => mem_union_right _ (mem x i c)) f).symm
  exact sum_congr rfl fun t _ => congrArg (· * f t) (eq t).symm

end
end Uniform2752.Machine.Completion
