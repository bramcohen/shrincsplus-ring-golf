import Uniform2752ReaderTagFibre
import ReaderCompletionCount2752

/-! Compute the tape-free joint_atom input on a completed product.
The unused complement of the selected kernel may be part of U. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {I J A B T U : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [Nonempty J] [DecidableEq J] [Fintype U] [Nonempty U]
    [DecidableEq A] [DecidableEq B]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (tag : ∀ i j, L (i,j) → Option T) (obs : ∀ i j, L (i,j) → A × B)
    (t : T)

def tagged (z : Copies L × J) : Prop := pick L tag z.2 z.1 = some t

theorem tag_pair {p : ProbComp A} {q : ProbComp B} (r : Replica p) (s : Replica q)
    (index : ↥(univ.filter (tagged L tag t)) ≃ (r.I × s.I) × U)
    (read : ∀ i, pick L obs i.val.2 i.val.1 = (r.out (index i).1.1,s.out (index i).1.2))
    (w : ℚ) (freq : onePair L (fun i j c => tag i j c = some t) ≤ w)
    (a : A) (b : B) :
    ENNReal.ofReal (onePair L (fun i j c => tag i j c = some t ∧ obs i j c = (a,b)) : ℝ) ≤
      ENNReal.ofReal (w : ℝ) * (Pr[= a | p] * Pr[= b | q]) := by
  have he := tag_fibre r s (tagged L tag t) (fun z => pick L obs z.2 z.1) index read a b
  have hx := selected_prob L (fun i j c => tag i j c = some t ∧ obs i j c = (a,b))
    (fun z => tagged L tag t z ∧ pick L obs z.2 z.1 = (a,b)) (fun _ => Iff.rfl)
  have ht := selected_prob L (fun i j c => tag i j c = some t)
    (tagged L tag t) (fun _ => Iff.rfl)
  rw [← hx, he, ht]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr freq)) le_rfl

end
end Uniform2752.Machine.Completion
