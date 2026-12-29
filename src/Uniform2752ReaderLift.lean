import Uniform2752ReaderTwoBases
import Uniform2752ReaderJointLaw

/-! Lift the tape-free law to completed exteriors. Normalized and
physical base draws have separate laws and may use different indices. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW OracleComp
open Uniform2754.Compiler Uniform2754.Compiler.Tape ReaderService.Panel
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

variable {A B I J : Type} [Fintype I] {q : ℕ}
    (C : (I × Tape q) × J → Type) [∀ i, Fintype (C i)]
    (L : I × J → Type) [∀ i, Fintype (L i)]
    (index : ∀ i d j, C ((i,d),j) ≃ L (i,j))
    (b : ∀ i j, L (i,j) → A) {p : ProbComp A}

def liftBase (e : I × Tape q) (j : J) (c : C (e,j)) : A :=
  b e.1 j (index e.1 e.2 j c)

theorem lift_places (law : Places L b p) :
    Places C (liftBase C L index b) p := by
  intro j f nn
  rw [law j f nn, umean_prod]
  congr 2
  apply umean_congr
  intro i
  refine (umean_const (Tape q) _).symm.trans ?_
  exact umean_congr fun d => (umean_equiv (index i d j) (fun c => f (b i j c))).symm

variable [Nonempty I] [DecidableEq I] [Fintype J] [DecidableEq J] [∀ i, Nonempty (C i)]

theorem lift_exchange (lo : 4 ≤ q) (phys : ∀ i j, L (i,j) → A)
    (source : Places L b p) (physical : Places L phys p)
    (install : J → A → B) (y : ∀ e j, C (e,j) → B)
    (matched : ∀ i j, Matched lo (C := fun d => C ((i,d),j))
      (fun d c => install j (phys i j (index i d j c))) (fun d c => y (i,d) j c)) :
    PreservesInstalled C (liftBase C L index b) install y :=
  change_base C _ _ (lift_places C L index b source) (lift_places C L index phys physical)
    install y (preserves_installed lo C (liftBase C L index phys) install y matched)

end
end Uniform2752.Machine.Completion
