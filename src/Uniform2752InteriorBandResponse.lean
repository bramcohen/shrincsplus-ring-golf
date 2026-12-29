import Mathlib

/-! A pooled tail pays for either response. Its mass is shared
between the two directions. Three scalar inequalities suffice for
every pair of nonnegative continuation values. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
set_option autoImplicit false
noncomputable section

structure Pair where
  left : ℚ
  right : ℚ

structure Allowance where
  left : ℚ
  right : ℚ
  tail : ℚ

def Pair.eval (p : Pair) (l r : ℚ) := p.left*l + p.right*r
def Allowance.eval (a : Allowance) (l r : ℚ) := a.left*l + a.right*r + a.tail*max l r

structure Fits (p : Pair) (a : Allowance) : Prop where
  left : p.left ≤ a.left + a.tail
  right : p.right ≤ a.right + a.tail
  total : p.left + p.right ≤ a.left + a.right + a.tail

variable {p : Pair} {a : Allowance} {l r : ℚ}

theorem Fits.eval (h : Fits p a) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    p.eval l r ≤ a.eval l r := by
  unfold Pair.eval Allowance.eval
  rcases le_total l r with e|e
  · rw [max_eq_right e]
    linarith only [mul_le_mul_of_nonneg_right h.total hl,
      mul_le_mul_of_nonneg_right h.right (sub_nonneg.mpr e)]
  rw [max_eq_left e]
  linarith only [mul_le_mul_of_nonneg_right h.total hr,
    mul_le_mul_of_nonneg_right h.left (sub_nonneg.mpr e)]

theorem fits_iff : Fits p a ↔ ∀ x y, 0 ≤ x → 0 ≤ y → p.eval x y ≤ a.eval x y := by
  refine ⟨fun h _ _ => h.eval,fun h => ?_⟩
  exact ⟨by simpa [Pair.eval,Allowance.eval] using h 1 0 zero_le_one le_rfl,
    by simpa [Pair.eval,Allowance.eval] using h 0 1 le_rfl zero_le_one,
    by simpa [Pair.eval,Allowance.eval] using h 1 1 zero_le_one zero_le_one⟩

theorem fits_of_overflow (h :
    max (p.left-a.left) 0 + max (p.right-a.right) 0 ≤ a.tail) : Fits p a := by
  have ll := le_max_left (p.left-a.left) 0
  have lr := le_max_right (p.left-a.left) 0
  have rl := le_max_left (p.right-a.right) 0
  have rr := le_max_right (p.right-a.right) 0
  constructor <;> linarith

theorem advance {old new : Pair} {prior fresh : Allowance} {x y : ℚ}
    (h : Fits old prior) (k : Fits new fresh)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    old.eval l r + new.eval l r ≤ prior.eval l r + fresh.eval l r ∧
    old.eval x y + new.eval l r ≤ prior.eval x y + fresh.eval l r :=
  ⟨add_le_add (h.eval hl hr) (k.eval hl hr),add_le_add (h.eval hx hy) (k.eval hl hr)⟩

#print axioms fits_iff
#print axioms advance
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
