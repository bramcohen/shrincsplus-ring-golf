import Uniform2754CallsUpper
namespace Uniform2754.Calls.Wire
open scoped Classical

/-- UNTESTED. Classical decoder for upper numbers: the unique `(p, c, x, y)` with
`n = upper p c x y`, if any. Uniqueness is `upper_unique`. -/
noncomputable def unupper (n : Nat) : Option (Place × Channel × Label × Label) :=
  if h : ∃ t : Place × Channel × Label × Label, n = upper t.1 t.2.1 t.2.2.1 t.2.2.2 then
    some h.choose
  else none

/-- UNTESTED. Left inverse: decoding an upper number returns its four fields. -/
theorem unupper_upper (p : Place) (c : Channel) (x y : Label) :
    unupper (upper p c x y) = some (p, c, x, y) := by
  have h : ∃ t : Place × Channel × Label × Label,
      upper p c x y = upper t.1 t.2.1 t.2.2.1 t.2.2.2 := ⟨(p, c, x, y), rfl⟩
  unfold unupper
  rw [dif_pos h]
  obtain ⟨a, b, d, e⟩ := upper_unique h.choose_spec
  exact congrArg some (Prod.ext a.symm (Prod.ext b.symm (Prod.ext d.symm e.symm)))

/-- UNTESTED. Numbers that are not upper numbers decode to nothing. -/
theorem unupper_eq_none {n : Nat}
    (h : ¬∃ t : Place × Channel × Label × Label, n = upper t.1 t.2.1 t.2.2.1 t.2.2.2) :
    unupper n = none := by
  unfold unupper
  rw [dif_neg h]

/-- UNTESTED. Whatever decodes is the number it came from. -/
theorem upper_of_unupper {n : Nat} {p : Place} {c : Channel} {x y : Label}
    (h : unupper n = some (p, c, x, y)) : n = upper p c x y := by
  unfold unupper at h
  by_cases e : ∃ t : Place × Channel × Label × Label, n = upper t.1 t.2.1 t.2.2.1 t.2.2.2
  · rw [dif_pos e] at h
    have q := Option.some.inj h
    have s := e.choose_spec
    rw [q] at s
    exact s
  · rw [dif_neg e] at h
    exact absurd h (by simp)

#print axioms unupper_upper
#print axioms unupper_eq_none
#print axioms upper_of_unupper
end Uniform2754.Calls.Wire
