import Uniform2752ReaderImageLift
import Uniform2752ReaderSourceAtoms

/-! Pull an exchange back along arbitrary per-tape indices. Both
marginal calculations can then be carried out before the tape draw. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Panel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem Matched.reindex {B : Type} {q : ℕ} {h : 4 ≤ q}
    {C L : Tape q → Type} {x y : ∀ d, L d → B}
    (m : Matched h x y) (e : ∀ d, C d ≃ L d) :
    Matched h (C := C) (fun d c => x d (e d c)) (fun d c => y d (e d c)) := by
  rcases m with same | ⟨p, before, after⟩
  · exact Or.inl fun d c => same d (e d c)
  · let r : ExchangePlan B C :=
      { P := p.P
        fin := p.fin
        N := p.N
        S := p.S
        bg := p.bg
        read := p.read
        index := fun d => (e d).trans (p.index d) }
    exact Or.inr ⟨r, fun d c => before d (e d c), fun d c => after d (e d c)⟩

end
end Uniform2754.Compiler.Tape.ReaderService.Panel

namespace Uniform2752.Machine.Completion
open OracleComp OracleComp.EvalDist
open Uniform2754.Compiler Uniform2754.Compiler.Tape ReaderService.Panel
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {A B I J : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [DecidableEq A] [DecidableEq B] {q : ℕ}
    (C : (I × Tape q) × J → Type) [∀ i, Fintype (C i)] [∀ i, Nonempty (C i)]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (index : ∀ i d j, C ((i,d),j) ≃ L (i,j))

theorem both_marginals (lo : 4 ≤ q) (b : ∀ i j, L (i,j) → A) {p : ProbComp A}
    (install : J → A → B) (z : ∀ i j, L (i,j) → B)
    (out : ∀ i j, Tape q → L (i,j) → B)
    (source : ∀ j t, Pr[= t | p] = ENNReal.ofReal (massAt L b j t : ℝ))
    (physical : ∀ j t, Pr[= t | install j <$> p] = ENNReal.ofReal (massAt L z j t : ℝ))
    (matched : ∀ i j, Matched lo (C := fun _ => L (i,j)) (fun _ => z i j) (out i j)) :
    Places C (liftBase C L index b) p ∧
    PreservesInstalled C (liftBase C L index b) install
      (fun e j c => out e.1 j e.2 (index e.1 e.2 j c)) := by
  have srcLaw := (places_atoms L b p).mpr source
  refine ⟨lift_places C L index b srcLaw, lift_image C L index lo b install z _
    srcLaw physical ?_⟩
  exact fun i j => (matched i j).reindex (C := fun d => C ((i,d),j)) (fun d => index i d j)

end
end Uniform2752.Machine.Completion
