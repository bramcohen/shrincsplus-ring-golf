import Uniform2754HighSourceRollingRecurrence

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section

def recoverJ (e : Bool) (w : Block) (p z : Census) : ℕ :=
  p.b - (if e then z.b - (w.marks-w.early+p.a) else z.c)

def recoverL (p z : Census) : ℕ := p.c+p.d-z.d

theorem lane_single (e : Bool) (w : Block) (p z : Census) :
    lane e w p z =
      reuse p.b p.c p.d (recoverJ e w p z) (recoverL p z) *
      advance e w p z (recoverJ e w p z) (recoverL p z) := by
  have hj : recoverJ e w p z ∈ range (p.b+1) :=
    mem_range.mpr (by unfold recoverJ; omega)
  have hl : recoverL p z ∈ range (p.c+p.d+1) :=
    mem_range.mpr (by unfold recoverL; omega)
  have inv : ∀ j l, admissible w p j l ∧ changed e w p j l = z →
      j = recoverJ e w p z ∧ l = recoverL p z := by
    rintro j l ⟨m, rfl⟩
    unfold admissible at m
    have bj := m.2.1
    have bl := m.2.2.1
    cases e <;> simp only [recoverJ, recoverL, changed, Bool.false_eq_true, if_true, if_false] <;> omega
  unfold lane
  rw [sum_eq_single_of_mem _ hj]
  · rw [sum_eq_single_of_mem _ hl]
    intro l _ ne
    have h : ¬ (admissible w p (recoverJ e w p z) l ∧
        changed e w p (recoverJ e w p z) l = z) :=
      fun a => ne (inv _ _ a).2
    rw [advance, if_neg h, mul_zero]
  intro j _ ne
  apply sum_eq_zero
  intro l _
  have h : ¬ (admissible w p j l ∧ changed e w p j l = z) :=
    fun a => ne (inv _ _ a).1
  rw [advance, if_neg h, mul_zero]

theorem phi_single (c d l : ℕ) :
    phi c d l = ∑ r ∈ range (c+1),
      if r ≤ l ∧ l-r ≤ d then
        (c.choose r : ℚ) * d.choose (l-r) * (1/3 : ℚ)^(l-r) else 0 := by
  unfold phi
  apply sum_congr rfl
  intro r _
  by_cases h : r ≤ l ∧ l-r ≤ d
  · have mem : l-r ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le h.2)
    rw [if_pos h, sum_eq_single_of_mem _ mem]
    · rw [if_pos (show r+(l-r) = l by omega)]
    intro s _ ne
    exact if_neg (show r+s ≠ l by omega)
  rw [if_neg h]
  apply sum_eq_zero
  intro s hs
  have bound := mem_range.mp hs
  exact if_neg (show r+s ≠ l by omega)

#print axioms lane_single
#print axioms phi_single

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
