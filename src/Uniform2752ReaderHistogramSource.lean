import Uniform2752ReaderLeafHistogram
import ReaderCompletion2752

/-! Derive representation of the source key from the actual index
equivalence. The local population sizes can depend on both inputs. -/
namespace Uniform2752.Machine.Completion
open OracleComp OracleComp.EvalDist ShrincsGolfCandidate.CodeW
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {I J Z K : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [Nonempty J] [DecidableEq J] [Fintype Z] [DecidableEq Z] [DecidableEq K]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z) (key : Z → K)

theorem histogram_source {p : ProbComp K} (r : Replica p) (e : Copies L × J ≃ r.I)
    (reads : ∀ z, r.out (e z) = key (pick L loc z.2 z.1)) :
    (histogram L loc key).Represents p := by
  refine histogram_rep L loc key p ?_
  intro k
  let f := fun a : K => if a = k then (1 : ℚ) else 0
  have nn : ∀ a, 0 ≤ f a := by intro a; unfold f; split <;> simp
  rw [joint_atom_law, ← atom_mean]
  refine (r.mean f nn).trans ?_
  refine congrArg (fun v : ℚ => ENNReal.ofReal (v : ℝ)) ?_
  let b := (Equiv.prodComm J (Copies L)).trans e
  rw [← umean_equiv b (fun i => f (r.out i)), umean_prod]
  refine umean_congr fun j => ?_
  refine Eq.trans ?_ (selected_mean L loc j (fun z => f (key z)))
  exact umean_congr fun w => congrArg f (reads (w,j))

end
end Uniform2752.Machine.Completion
