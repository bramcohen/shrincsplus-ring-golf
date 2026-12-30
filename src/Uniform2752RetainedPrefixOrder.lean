import Uniform2752RetainedPrefixSchedule

/-! Order a finite family by date and priority. An arbitrary
enumeration breaks remaining ties without reference to the tapes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {X : Type} [Fintype X]

theorem enumerate (f : X → ℕ) :
    ∃ e : Fin (Fintype.card X) ≃ X, Monotone (fun i => f (e i)) := by
  let idx := Fintype.equivFin X
  let r := fun x => f x * Fintype.card X + (idx x).val
  have strict (x y : X) (h : f x < f y) : r x < r y := by
    have le := Nat.mul_le_mul_right (Fintype.card X) (show (f x).succ ≤ f y from h)
    rw [Nat.succ_mul] at le
    unfold r
    have := (idx x).isLt
    omega
  have inj : Function.Injective r := by
    intro x y eq
    have h : f x = f y := le_antisymm (le_of_not_gt fun a => (strict y x a).ne eq.symm)
      (le_of_not_gt fun a => (strict x y a).ne eq)
    apply idx.injective
    apply Fin.ext
    unfold r at eq
    rw [h] at eq
    exact Nat.add_left_cancel eq
  let R := univ.image r
  have size : R.card = Fintype.card X := (card_image_of_injective _ inj).trans card_univ
  let z := R.orderEmbOfFin size
  have find (i : Fin (Fintype.card X)) : ∃ x, r x = z i := by
    obtain ⟨x,_,h⟩ := mem_image.mp (R.orderEmbOfFin_mem size i)
    exact ⟨x,h⟩
  choose g hg using find
  have gi : Function.Injective g := fun i j eq => z.injective
    ((hg i).symm.trans ((congrArg r eq).trans (hg j)))
  have bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,Fintype.card_fin _⟩
  refine ⟨Equiv.ofBijective g bij,?_⟩
  intro i j h
  change f (g i) ≤ f (g j)
  by_contra! lt
  have bad := strict _ _ lt
  rw [hg,hg] at bad
  exact (not_lt_of_ge (z.monotone h)) bad

#print axioms enumerate
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
