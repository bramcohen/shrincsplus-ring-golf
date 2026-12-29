import ReaderDestinationMatch2752
import Uniform2754ImagesFill

/-! ReaderMixture §2. Transfer the installed marginal between normalized
and physical base draws. The two assignments can differ pointwise. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {A B E J : Type} [Fintype E]
    (C : E × J → Type) [∀ i, Fintype (C i)]
    (x x' : ∀ e j, C (e,j) → A) {p : ProbComp A}

theorem equal_means (src : Places C x p) (phys : Places C x' p)
    (j : J) (g : A → ℚ) (nn : ∀ a, 0 ≤ g a) :
    umean E (fun e => umean (C (e,j)) (fun c => g (x e j c))) =
    umean E (fun e => umean (C (e,j)) (fun c => g (x' e j c))) := by
  have pos (v : ∀ e j, C (e,j) → A) :
      0 ≤ umean E (fun e => umean (C (e,j)) (fun c => g (v e j c))) :=
    umean_nonneg fun e => umean_nonneg fun c => nn _
  have eq := congrArg ENNReal.toReal ((src j g nn).symm.trans (phys j g nn))
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (pos x)),
      ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (pos x'))] at eq
  exact_mod_cast eq

theorem change_base (src : Places C x p) (phys : Places C x' p)
    (install : J → A → B) (y : ∀ e j, C (e,j) → B)
    (law : PreservesInstalled C x' install y) :
    PreservesInstalled C x install y := by
  intro j f nn
  exact (law j f nn).trans
    (equal_means C x' x phys src j (fun a => f (install j a)) (fun _ => nn _))

end
end Uniform2752.Machine.Completion
