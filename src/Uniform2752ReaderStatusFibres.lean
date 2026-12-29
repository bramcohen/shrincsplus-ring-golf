import Uniform2752ReaderKeySlice

/-! Freeze a finite status in the exterior while retaining the entire
conditional population as a local completion. This allows the free
words to vary and the same status to be shared across key halves. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {W T J A : Type} [Fintype W] [Fintype T] [DecidableEq T]

theorem mean_by_status (tag : W → T) (f : W → ℚ) :
    umean W (fun w => umean {v // tag v = tag w} (fun v => f v.val)) = umean W f := by
  let avg (t : T) := umean {v // tag v = t} (fun v => f v.val)
  have regroup (g : W → ℚ) :
      ∑ w, g w = ∑ t : T, ∑ v : {v // tag v = t}, g v.val := by
    let h := fun z : (Σ t, {v // tag v = t}) => g z.2.val
    exact (Fintype.sum_equiv (Equiv.sigmaFiberEquiv tag).symm g h (fun _ => rfl)).trans
      (Fintype.sum_sigma h)
  change (∑ w, avg (tag w)) / Fintype.card W = (∑ w, f w) / Fintype.card W
  rw [regroup, regroup f]
  refine congrArg (fun x : ℚ => x / Fintype.card W) (sum_congr rfl fun t _ => ?_)
  have const (v : {v // tag v = t}) : avg (tag v.val) = avg t := congrArg avg v.property
  simp only [const, sum_const, card_univ, nsmul_eq_mul]
  cases isEmpty_or_nonempty {v // tag v = t} with
  | inl he => simp
  | inr hn =>
    unfold avg umean
    have hnz : (Fintype.card {v // tag v = t} : ℚ) ≠ 0 := by positivity
    field_simp

variable (status : W → T) (atKey : J → W → T)
    (align : J → Equiv.Perm W) (same : ∀ j w, atKey j (align j w) = status w)

abbrev LocalStatus (ij : W × J) := {v // atKey ij.2 v = status ij.1}

omit [Fintype W] [Fintype T] [DecidableEq T] in
include same in
theorem status_nonempty (ij : W × J) : Nonempty (LocalStatus status atKey ij) :=
  ⟨⟨align ij.2 ij.1, same ij.2 ij.1⟩⟩

include same in
theorem status_mean (j : J) (f : W → ℚ) :
    umean W (fun i => umean (LocalStatus status atKey (i,j)) (fun v => f v.val)) =
      umean W f := by
  let avg (t : T) := umean {v // atKey j v = t} (fun v => f v.val)
  refine Eq.trans ?_ (mean_by_status (atKey j) f)
  refine Eq.trans ?_ (umean_equiv (align j) (fun v => avg (atKey j v)))
  exact umean_congr fun i => congrArg avg (same j i).symm

include same in
theorem status_places {p : ProbComp A} (x : J → W → A)
    (base : ∀ j, ∀ f : A → ℚ, (∀ a, 0 ≤ f a) →
      expectedValue p (fun a => ENNReal.ofReal (f a : ℝ)) =
        ENNReal.ofReal (umean W (fun w => f (x j w)) : ℝ)) :
    Places (LocalStatus status atKey) (fun _ j c => x j c.val) p := by
  intro j f nn
  rw [base j f nn, status_mean status atKey align same j (fun w => f (x j w))]

end
end Uniform2752.Machine.Completion
