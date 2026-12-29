import Uniform2752ReaderReindex

/-! Combine slice exchanges into one exchange, with no restriction
on relative slice sizes. An idle slice uses an empty free set. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Panel
open Alias29.U2752.Coupled
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {B W T : Type} {q : ℕ} (h : 4 ≤ q)

private def idlePlan [Fintype W] (x : W → B) : ExchangePlan B (fun _ : Tape q => W) where
  P := W
  N := fun _ => ∅
  S := fun _ _ => {
    k := fun _ _ => none
    pre := fun _ _ _ _ => rfl
    inN := fun _ _ _ e => nomatch e
    distinct := fun _ _ _ _ e => nomatch e }
  bg := fun _ _ => 0
  read := fun w _ _ => x w
  index := fun _ => {
    toFun := fun w => ⟨w,fun _ => 0⟩
    invFun := Sigma.fst
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨w,f⟩
      have e : (fun _ : Cells (∅ : Finset ShrincsGolf.Query) => (0 : BitVec 256)) = f := by
        funext a
        exact False.elim (Finset.notMem_empty _ a.property)
      exact congrArg (Sigma.mk w) e }

private theorem hasPlan [Fintype W] (x : W → B) (y : Tape q → W → B)
    (m : Matched h (C := fun _ => W) (fun _ => x) y) :
    ∃ p : ExchangePlan B (fun _ : Tape q => W),
      (∀ d c, x c = initialSample h p.N p.bg p.read d (p.index d c)) ∧
      (∀ d c, y d c = finalSample h p.N p.S p.bg p.read d (p.index d c)) := by
  rcases m with same | p
  · exact ⟨idlePlan x,fun _ _ => rfl,same⟩
  · exact p

theorem match_slices [Fintype T] (C : T → Type) [∀ t, Fintype (C t)]
    (x : (Σ t, C t) → B) (y : Tape q → (Σ t, C t) → B)
    (m : ∀ t, Matched h (C := fun _ => C t) (fun _ c => x ⟨t,c⟩)
      (fun d c => y d ⟨t,c⟩)) :
    Matched h (C := fun _ => Σ t, C t) (fun _ => x) y := by
  choose p before after using fun t =>
    hasPlan h (fun c => x ⟨t,c⟩) (fun d c => y d ⟨t,c⟩) (m t)
  let plan : ExchangePlan B (fun _ : Tape q => Σ t, C t) :=
    { P := Σ t, (p t).P
      N := fun z => (p z.1).N z.2
      S := fun z => (p z.1).S z.2
      bg := fun z => (p z.1).bg z.2
      read := fun z => (p z.1).read z.2
      index := fun d => (Equiv.sigmaCongrRight (fun t => (p t).index d)).trans
        { toFun := fun z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩
          invFun := fun z => ⟨z.1.1,⟨z.1.2,z.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } }
  exact Or.inr ⟨plan, fun d c => before c.1 d c.2, fun d c => after c.1 d c.2⟩

theorem match_fibres [Fintype T] [DecidableEq T] [Fintype W] (tag : W → T)
    (x : W → B) (y : Tape q → W → B)
    (m : ∀ t, Matched h (C := fun _ => {w // tag w = t})
      (fun _ c => x c.val) (fun d c => y d c.val)) :
    Matched h (C := fun _ => W) (fun _ => x) y := by
  let e : W ≃ (Σ t, {w // tag w = t}) :=
    { toFun := fun w => ⟨tag w,⟨w,rfl⟩⟩
      invFun := fun z => z.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨t,w,rfl⟩; rfl }
  exact (match_slices h (fun t => {w // tag w = t})
    (fun z => x z.2.val) (fun d z => y d z.2.val) m).reindex
      (C := fun _ => W) (fun _ => e)

end
end Uniform2754.Compiler.Tape.ReaderService.Panel
