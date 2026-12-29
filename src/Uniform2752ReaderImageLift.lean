import Uniform2752ReaderImageLaw

/-! The physical input is the mass of each pre-exchange installed
sample on the tape-free exterior. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW OracleComp OracleComp.EvalDist
open Uniform2754.Compiler Uniform2754.Compiler.Tape ReaderService.Panel
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {A B I J : Type} [Fintype I] [DecidableEq B] {q : ℕ}
    (C : (I × Tape q) × J → Type) [∀ i, Fintype (C i)]
    (L : I × J → Type) [∀ i, Fintype (L i)]
    (index : ∀ i d j, C ((i,d),j) ≃ L (i,j))

private theorem marginal (b : ∀ i j, L (i,j) → A) (j : J) (f : A → ℚ) :
    umean (I × Tape q) (fun e => umean (C (e,j)) (fun c => f (liftBase C L index b e j c))) =
      umean I (fun i => umean (L (i,j)) (fun c => f (b i j c))) := by
  rw [umean_prod]
  refine umean_congr fun i => ?_
  refine Eq.trans ?_ (umean_const (Tape q) _)
  exact umean_congr fun d => umean_equiv (index i d j) (fun c => f (b i j c))

variable [Nonempty I] [DecidableEq I] [Fintype J] [DecidableEq J] [∀ i, Nonempty (C i)]

theorem lift_image (lo : 4 ≤ q) (b : ∀ i j, L (i,j) → A) {p : ProbComp A}
    (install : J → A → B) (z : ∀ i j, L (i,j) → B) (y : ∀ e j, C (e,j) → B)
    (source : Places L b p)
    (physical : ∀ j t, Pr[= t | install j <$> p] = ENNReal.ofReal (massAt L z j t : ℝ))
    (matched : ∀ i j, Matched lo (C := fun d => C ((i,d),j))
      (fun d c => z i j (index i d j c)) (fun d c => y (i,d) j c)) :
    PreservesInstalled C (liftBase C L index b) install y := by
  intro j f nn
  have exchange := preserves_installed lo C (liftBase C L index z) (fun _ => id) y matched
  exact (exchange j f nn).trans ((marginal C L index z j f).trans
    ((image_law L b install z source physical j f nn).trans
      (marginal C L index b j (fun a => f (install j a))).symm))

end
end Uniform2752.Machine.Completion
