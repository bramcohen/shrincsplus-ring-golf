import ReaderReplica2752
import Uniform2752ReaderPreparation

/-! ReaderPreparation2752 §1. Convert the replicated source law into
Leaves.Represents without identifying copies that have the same key. -/
namespace Uniform2752.Machine.Replica
open ShrincsGolfCandidate.CodeW (umean umean_prod_fst)
open Uniform2752.Reader.Prep (Leaves)
open Finset OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false

variable {K : Type} {p : ProbComp K} (r : Replica p)

/-- Allow independent unused coordinates in a physical preparation. -/
def pad (J : Type) [Fintype J] [Nonempty J] : Replica p where
  I := r.I × J
  out z := r.out z.1
  mean := by
    intro f hf
    rw [umean_prod_fst (B := J) (fun i => f (r.out i))]
    exact r.mean f hf

def leaves : Leaves K r.I where
  p _ := 1 / Fintype.card r.I
  p_nn _ := by positivity
  key := r.out

theorem represents [DecidableEq K] : r.leaves.Represents p := by
  intro k
  let f (y : K) : ℚ := if y = k then 1 else 0
  have nn : ∀ y, 0 ≤ f y := by intro y; unfold f; split <;> simp
  have atom : expectedValue p (fun y => ENNReal.ofReal (f y : ℝ)) = Pr[= k | p] := by
    rw [expectedValue_def, tsum_eq_single k]
    · simp [f]
    · intro y hy
      simp [f, hy]
  have mass : r.leaves.mass k = umean r.I (fun i => f (r.out i)) := by
    change (∑ _i ∈ univ.filter (fun i => r.out i = k), (1 : ℚ) / Fintype.card r.I) =
      (∑ i, f (r.out i)) / Fintype.card r.I
    rw [← sum_div, sum_filter]
  rw [mass, ← atom]
  exact r.mean f nn

#print axioms pad
#print axioms represents
end
end Uniform2752.Machine.Replica
