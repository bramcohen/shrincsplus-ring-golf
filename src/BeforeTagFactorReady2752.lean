import Uniform2752ReaderPanels

/-!
# Entry 32 (`1.1.1.12.10`): `BeforeTagFactor`

Tag factorization before assigning the logged reader leaf (`TagPanels2752.md` §1),
preserving the explicit fallback on an empty fibre.
-/

set_option autoImplicit false

theorem Ready2752.BeforeTagFactor.checked
    {W B A : Type} (tag : W → Option B) (read : W → A)
    (fallback : B → A) :
    (∃ f : B → A, ∀ w b, tag w = some b → f b = read w) ↔
    ∀ u v b, tag u = some b → tag v = some b → read u = read v := by
  constructor
  · rintro ⟨f, hf⟩ u v b hu hv
    rw [← hf u b hu, hf v b hv]
  · intro h
    classical
    refine ⟨fun b => if ex : ∃ w, tag w = some b then read (Classical.choose ex) else fallback b, ?_⟩
    intro w b hw
    have ex : ∃ u, tag u = some b := ⟨w, hw⟩
    rw [dif_pos ex]
    exact h (Classical.choose ex) w b (Classical.choose_spec ex) hw

#print axioms Ready2752.BeforeTagFactor.checked
