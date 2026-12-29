import ReaderCompletion2752
import Mathlib.Data.ENNReal.Inv

/-! ReaderCompletion2752. Convert a one-pair bound on the mass of an
event relative to a key into a count on the full grid. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

theorem count_scale {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop)
    [DecidablePred P] :
    ((univ.filter P).card : ENNReal) =
      (Fintype.card Ω : ENNReal) *
        ENNReal.ofReal (umean Ω (fun i => if P i then 1 else 0) : ℝ) := by
  have hc : ((univ.filter P).card : ℚ) =
      Fintype.card Ω * umean Ω (fun i => if P i then 1 else 0) := by
    unfold umean
    rw [mul_div_cancel₀ _ (by positivity : (Fintype.card Ω : ℚ) ≠ 0), card_filter]
    push_cast
    simp
  have h := congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) hc
  simpa only [Rat.cast_natCast, Rat.cast_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast] using h

theorem count_compare {Ω : Type} [Fintype Ω] [Nonempty Ω] (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] (w : ENNReal)
    (h : ENNReal.ofReal (umean Ω (fun i => if P i then 1 else 0) : ℝ) ≤
        ENNReal.ofReal (umean Ω (fun i => if Q i then 1 else 0) : ℝ) * w) :
    ((univ.filter P).card : ENNReal) ≤ ((univ.filter Q).card : ENNReal) * w := by
  rw [count_scale P, count_scale Q, mul_assoc]
  exact mul_le_mul' le_rfl h
variable {E J : Type} [Fintype E] [Nonempty E] [DecidableEq E]
    [Fintype J] [Nonempty J] [DecidableEq J]
    (C : E × J → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]

def onePair (P : ∀ e j, C (e,j) → Prop) : ℚ :=
  umean J (fun j => umean E (fun e => umean (C (e,j)) (fun c => if P e j c then 1 else 0)))

omit [Nonempty E] [Nonempty J] in
theorem selected_prob (P : ∀ e j, C (e,j) → Prop)
    (U : Copies C × J → Prop) [DecidablePred U]
    (ok : ∀ z, U z ↔ P z.1.1 z.2 (z.1.2 (z.1.1,z.2))) :
    umean (Copies C × J) (fun z => if U z then 1 else 0) = onePair C P := by
  trans umean (J × Copies C) (fun v => if U (v.2,v.1) then 1 else 0)
  · exact umean_equiv (Equiv.prodComm _ _) (fun v => if U (v.2,v.1) then 1 else 0)
  rw [umean_prod]
  refine umean_congr fun j => ?_
  refine Eq.trans ?_ (selected_mean C P j (fun b => if b then 1 else 0))
  refine umean_congr fun ω => ?_
  by_cases h : P ω.1 j (ω.2 (ω.1,j)) <;> simp [pick, ok (ω,j), h]

theorem count_selected (P Q : ∀ e j, C (e,j) → Prop)
    (U V : Copies C × J → Prop) [DecidablePred U] [DecidablePred V]
    (hu : ∀ z, U z ↔ P z.1.1 z.2 (z.1.2 (z.1.1,z.2)))
    (hv : ∀ z, V z ↔ Q z.1.1 z.2 (z.1.2 (z.1.1,z.2)))
    (w : ENNReal) (law : ENNReal.ofReal (onePair C P : ℝ) ≤
      ENNReal.ofReal (onePair C Q : ℝ) * w) :
    ((univ.filter U).card : ENNReal) ≤ ((univ.filter V).card : ENNReal) * w := by
  apply count_compare U V
  rw [selected_prob C P U hu, selected_prob C Q V hv]
  exact law

#print axioms count_scale
#print axioms count_compare
#print axioms selected_prob
#print axioms count_selected
end
end Uniform2752.Machine.Completion
