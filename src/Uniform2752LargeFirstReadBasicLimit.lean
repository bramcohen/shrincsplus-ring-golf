import Uniform2752LargeFirstReadBoardBase

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

namespace Board

variable {N : Type} [Fintype N] (k : Fin 3) (q m : ℕ) (date : N → ℕ)
    (v : Interval) (g : Bool) (d : ℕ)

def initialCost : ℚ :=
  Retained.Local.basicPrice (Event.width k) q v.start +
    (Retained.Local.exitPrice (Event.width k) m v.start g : ℚ) +
    ∑ n, Reads.immediate v.start (date n) g

theorem basic_eq (hd : d ≤ q) :
    max 0 (basic k q m date v g d) =
      (initialCost k q m date v g - d) / Retained.Prefix.scale v := by
  have hd' : (d : ℚ) ≤ Retained.Local.basicPrice (Event.width k) q v.start :=
    le_trans (Nat.cast_le.mpr hd) (le_max_left ..)
  have nn : 0 ≤ ∑ n, Reads.immediate v.start (date n) g :=
    sum_nonneg fun _ _ => Reads.immediate_nn ..
  have pos : 0 ≤ basic k q m date v g d :=
    div_nonneg (add_nonneg (sub_nonneg.mpr hd') (add_nonneg (Nat.cast_nonneg _) nn))
      (by unfold Retained.Prefix.scale; positivity)
  rw [max_eq_right pos]
  unfold basic initialCost
  ring

theorem basic_limit (hd : d ≤ q) {a b x y P : ℚ}
    (ha : a ≤ x / Retained.Prefix.scale v) (hb : b ≤ y / Retained.Prefix.scale v)
    (cap : initialCost k q m date v g + x + y ≤ P) :
    max 0 (basic k q m date v g d) + a + b ≤ (P - d) / Retained.Prefix.scale v := by
  rw [basic_eq k q m date v g d hd]
  refine (add_le_add (add_le_add le_rfl ha) hb).trans ?_
  rw [← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold Retained.Prefix.scale; positivity)
  rw [show initialCost k q m date v g - d + x + y =
      initialCost k q m date v g + x + y - d by ring]
  exact sub_le_sub cap le_rfl

#print axioms basic_limit
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
