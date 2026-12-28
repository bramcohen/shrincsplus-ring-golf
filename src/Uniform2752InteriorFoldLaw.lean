import Alias29ContactsDraw
import Alias29ContactsStrip

/-!
# The product law of InteriorFold: transport along `draw`

InteriorFold plan §3, *Product law* (`docs/reduction/Uniform2754WorkerThreeInteriorFoldPlan.md`).
Averages over a target ticket and a bucket of helper tickets are transported along
`draw k : Ticket ≃ Core k × Vector11 × Column × Other k` (`avg_draw`, `avg_bucket_draw`), and a
coordinate an integrand does not read is eliminated (`avg_fst`, `avg_snd`).  With `drawSite` and
`sameEnd` the sites through turn 44 and the terminal of a ticket are read off the drawn `Core` and
column, so events of the contact game become events of independent uniform coordinates.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace InteriorFold.Law

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_equiv (e : X ≃ Y) (f : X → ℚ) : avg f = avg (fun y => f (e.symm y)) := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm

theorem avg_const [Nonempty X] (c : ℚ) : avg (fun _ : X => c) = c := by
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem avg_prod (f : X × Y → ℚ) : avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div, mul_comm]

/-- An integrand that ignores the second coordinate. -/
theorem avg_fst [Nonempty Y] (g : X → ℚ) : avg (fun z : X × Y => g z.1) = avg g := by
  rw [avg_prod]
  simp only [avg_const]

/-- An integrand that ignores the first coordinate. -/
theorem avg_snd [Nonempty X] (g : Y → ℚ) : avg (fun z : X × Y => g z.2) = avg g := by
  rw [avg_prod]
  exact avg_const (avg g)

theorem avg_mono {f g : X → ℚ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

variable (k : Fin 3)

/-- The target ticket, drawn. -/
theorem avg_draw (f : Ticket → ℚ) : avg f = avg (fun z => f ((draw k).symm z)) :=
  avg_equiv (draw k) f

/-- A bucket of helper tickets, drawn coordinatewise. -/
theorem avg_bucket_draw {n : ℕ} (f : Bucket n → ℚ) :
    avg f = avg (fun z : Fin n → (Core k × Vector11 × Column × Event.Other k) =>
      f (fun l => (draw k).symm (z l))) :=
  avg_equiv ((Equiv.refl (Fin n)).arrowCongr (draw k)) f

/-- The site of a drawn ticket through turn 44 reads only its `Core`. -/
theorem site_draw (z : Core k × Vector11 × Column × Event.Other k) (j : ℕ) (h : j ≤ 44) :
    (Event.path k ((draw k).symm z)).site j = (routeOf k z.1).site j := by
  rw [← drawSite k _ j h, Equiv.apply_symm_apply]

/-- The terminal of a drawn ticket reads only its `Core` and column. -/
theorem terminal_draw (z : Core k × Vector11 × Column × Event.Other k) :
    Event.terminal k ((draw k).symm z) = realize ((routeOf k z.1).site 44) z.2.2.1 := by
  rw [← sameEnd k, Equiv.apply_symm_apply]

#print axioms avg_bucket_draw
#print axioms site_draw
#print axioms terminal_draw

end InteriorFold.Law
end
end Short2755.Primary.RootGame.Alias29.Reentry
