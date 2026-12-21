import Uniform2754OrderedRouteBounds
import Mathlib.Data.Fintype.Basic
namespace Short2755.Primary.RootGame.Alias29.Reentry.Cover.Reach
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def young (i : ℕ) := if i ≤ 4 then 1 else 0
def old (i : ℕ) := if i ≤ 4 then 0 else 1

/-- Upper endpoint after s markers in generations 0..4 and d later ones.
The flag records an initial half-width tile. -/
def upper (h : ℕ) (flag : Bool) (s d : ℕ) : ℤ :=
  if s = 1 ∧ d = 9 then 7 * size (h-3)
  else size (h-2) * (if s = 0 then 0 else if s = 1 then (if flag then 2 else 1) else 3)
    + (d:ℤ) * size (h-5) - (if d = 0 then 0 else size (h-6))

def advance (h i : ℕ) (r : ℤ) := R h i (tile h r i).2

theorem mono (h i : ℕ) {r t : ℤ} (hr : r ≤ t) : advance h i r ≤ advance h i t := by
  let d := size (h-i-1)
  have p : 0 < 2*d := by have : 1 ≤ d := size_pos _; omega
  have e : (tile h r i).2 ≤ (tile h t i).2 :=
    (Int.le_ediv_iff_mul_le p).mpr
      (le_trans ((Int.le_ediv_iff_mul_le p).mp
        (show (r+d)/(2*d) ≤ (r+d)/(2*d) from le_rfl)) (by omega : r+d ≤ t+d))
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_right (by omega)
    (show (0:ℤ) ≤ size (h-i-1) from le_trans (by decide) (size_pos _)))

def Certificate (h : ℕ) : Prop :=
  ∀ f : Bool, ∀ a : Fin 3, ∀ b : Fin 11, let s := a.val; let d := b.val; s+d ≤ 10 →
    upper h f s d < size h ∧
    (s < 2 → s+d < 10 → f = false → upper h f s d < size (h-1)) ∧
    ∀ z : Fin 9, let i := z.val; 0 < i → s + young i ≤ 2 → s+d < 10 →
      advance h i (upper h f s d) ≤ upper h f (s + young i) (d + old i)

instance (h : ℕ) : Decidable (Certificate h) := by unfold Certificate; infer_instance

theorem checked {h : ℕ} (hh : h = 10 ∨ h = 11) : Certificate h := by
  rcases hh with rfl|rfl <;> decide +kernel

#print axioms mono
#print axioms checked
end Short2755.Primary.RootGame.Alias29.Reentry.Cover.Reach
