import Uniform2752ReaderSelector

/-! Atom form of the selector marginal, including ineligible leaves
and zero selector weights. -/
namespace Uniform2752.Reader.Prep.Leaves
open Short2755.Primary.RateAudit Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {K Z I : Type} [Fintype Z] [DecidableEq K] [Fintype I]
    (L : Leaves K Z) (eligible : K → Prop) (law : Z → Law I)

theorem selector_atom (z : Z) (i : I) :
    let T := L.select eligible (S := fun _ => I) law
    ∑ b ∈ univ.filter (fun b : T.B => (b.val.1, b.val.2) = (z,i)), T.w b =
      (if eligible (L.key z) then L.p z else 0) * (law z).wt i := by
  let pair : (Σ _ : Z, I) := ⟨z, i⟩
  let a := L.active eligible (S := fun _ => I) law
  let w := L.weight (S := fun _ => I) law
  let f := fun x : (Σ _ : Z, I) =>
    if (x.1,x.2) = (z,i) then (if eligible (L.key x.1) then w x else 0) else 0
  have e : ∑ x, f x = (if eligible (L.key z) then L.p z else 0) * (law z).wt i := by
    rw [sum_eq_single pair]
    · simp only [f, pair, if_true, w, weight]
      split <;> simp
    · rintro ⟨y,j⟩ _ ne
      exact if_neg (fun h => ne (by
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        rfl))
    · simp
  have zero : ∑ x : {x // ¬a x}, f x.val = 0 := by
    refine sum_eq_zero fun x _ => ?_
    unfold f
    split
    · split
      · next h =>
        exact le_antisymm (le_of_not_gt fun hp => x.property ⟨h,hp⟩)
          (L.weight_nn (S := fun _ => I) law x.val)
      · rfl
    · rfl
  rw [← Fintype.sum_subtype_add_sum_subtype a, zero, add_zero] at e
  dsimp only
  rw [sum_filter, ← e]
  refine sum_congr rfl fun b _ => ?_
  unfold f
  rw [if_pos b.property.1]
  rfl

end
end Uniform2752.Reader.Prep.Leaves
