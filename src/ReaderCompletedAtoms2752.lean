import ReaderCompletionCount2752
import ReaderPermuted2752
import Uniform2752ReaderPreparation

/-! ReaderCompletion2752. Lift a single-pair joint law of key, tag and
reader atom to the per-key histogram. The key denominator comes from
the source replica. No division by a possibly zero key mass is needed. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open Uniform2752.Reader.Prep (Tags)
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K Z E J Y : Type} [Fintype Z] [DecidableEq K]
    [Fintype E] [Nonempty E] [DecidableEq E]
    [Fintype J] [Nonempty J] [DecidableEq J]
    (C : E × J → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    {p : ProbComp K} (r : Replica p) (e : Copies C × J ≃ r.I)
    (T : Tags K Z) (rep : T.Represents p)

include rep in
theorem key_law (k : K) :
    ENNReal.ofReal (umean (Copies C × J) (fun i => if r.out (e i) = k then 1 else 0) : ℝ) =
      ENNReal.ofReal (T.mass k : ℝ) := by
  let f (v : K) : ℚ := if v = k then 1 else 0
  have nnf : ∀ v, 0 ≤ f v := by intro v; unfold f; split <;> simp
  exact ((r.reindex e).mean f nnf).symm.trans ((atom_mean p k).trans (rep k))

include rep in
/-- Specialize prob to the point mass of the reader atom at tag b. -/
theorem atom_count [DecidableEq T.B] [DecidableEq Y]
    (key : ∀ a j, C (a,j) → K)
    (tag : ∀ a j, C (a,j) → Option T.B)
    (obs : ∀ a j, C (a,j) → Y)
    (source : ∀ i, r.out (e i) = pick C key i.2 i.1)
    (k : K) (b : T.B) (y : Y) (prob : ENNReal)
    (joint : ENNReal.ofReal (onePair C (fun a j c =>
        key a j c = k ∧ tag a j c = some b ∧ obs a j c = y) : ℝ) ≤
        ENNReal.ofReal (((if T.tagKey b = k then T.w b else 0) : ℚ) : ℝ) * prob) :
    let ids := univ.filter (fun i => r.out (e i) = k)
    (((ids.filter fun i => pick C tag i.2 i.1 = some b).filter
        fun i => pick C obs i.2 i.1 = y).card : ENNReal) ≤
      (ids.card : ENNReal) * ENNReal.ofReal ((T.xi k).wt (some b) : ℝ) * prob := by
  dsimp only
  rw [filter_filter, filter_filter, mul_assoc]
  apply count_compare
  rw [key_law C r e T rep, ← mul_assoc, ← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (T.mass_nn k)),
    ← Rat.cast_mul, T.rect]
  have hs := selected_prob C
    (fun a j c => key a j c = k ∧ tag a j c = some b ∧ obs a j c = y)
    (fun i => r.out (e i) = k ∧ pick C tag i.2 i.1 = some b ∧ pick C obs i.2 i.1 = y)
    (fun i => by simp only [source, pick])
  rw [hs]
  exact joint

#print axioms key_law
#print axioms atom_count
end
end Uniform2752.Machine.Completion
