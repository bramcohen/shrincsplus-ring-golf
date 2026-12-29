import Uniform2752ReaderMatchSlices
import ReaderMatch2752

/-! Transfer an indexed exchange between two uniform populations
with the same joint readout. The readout can include protected
source data as well as the installed sample. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Panel
open ShrincsGolfCandidate.CodeW
open _root_.Uniform2752.Machine.Completion (match_law)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {A B W V : Type} [Fintype W] [Fintype V] {q : ℕ} {h : 4 ≤ q}

theorem repeat_match (x : V → B) (y : Tape q → V → B)
    (m : Matched h (C := fun _ => V) (fun _ => x) y) :
    Matched h (C := fun _ => W × V) (fun _ z => x z.2) (fun d z => y d z.2) := by
  let e : W × V ≃ (Σ _ : W, V) :=
    { toFun := fun z => ⟨z.1,z.2⟩
      invFun := fun z => (z.1,z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (match_slices h (fun _ : W => V) (fun z => x z.2)
    (fun d z => y d z.2) (fun _ => m)).reindex (C := fun _ => W × V) (fun _ => e)

variable [Nonempty W] [Nonempty V]

theorem match_product (x : W → A) (z : V → A) (read : A → B)
    (y : Tape q → V → B)
    (same : ∀ f : A → ℚ, (∀ a, 0 ≤ f a) →
      umean W (fun w => f (x w)) = umean V (fun v => f (z v)))
    (m : Matched h (C := fun _ => V) (fun _ v => read (z v)) y) :
    ∃ e : Equiv.Perm (W × V), (∀ c, z (e c).2 = x c.1) ∧
      Matched h (C := fun _ => W × V) (fun _ c => read (x c.1))
        (fun d c => y d (e c).2) := by
  obtain ⟨e,he⟩ := match_law (fun c : W × V => x c.1) (fun c => z c.2) (by
    intro f nn
    rw [umean_prod_fst (fun w => f (x w)), umean_prod, same f nn]
    simp only [umean_const])
  refine ⟨e,he,?_⟩
  have old := (repeat_match (W := W) (fun v => read (z v)) y m).reindex
    (C := fun _ => W × V) (fun _ => e)
  simp only [he] at old
  exact old

end
end Uniform2754.Compiler.Tape.ReaderService.Panel
