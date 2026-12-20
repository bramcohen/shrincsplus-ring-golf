import Uniform2754HighSourceOrderedEventOrdPinTransport
import Mathlib.Tactic.Linarith

/-! A separate allowance at one column gives an additive residual term.
The routing is unchanged. This uses only the excess over the diagonal
outside the chosen column. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
open Finset
noncomputable section
variable {ι : Type} [DecidableEq ι] (J cap : ι → ℝ) {S : Finset ι} {z : ι} {L : ℝ}

theorem anchor_column (hz : z ∈ S) :
    ∑ y ∈ S, W J cap (fun _ => z) y z =
      J z + ∑ y ∈ S.erase z, excess J cap y := by
  rw [column J cap _ hz]
  simp
  rw [← sum_erase_add _ _ hz,add_comm _ (excess J cap z),← add_assoc,balance]

theorem overflow (hz : z ∈ S)
    (h : ∑ y ∈ S.erase z, excess J cap y ≤ cap z - J z + L)
    (x : ι) (hx : x ∈ S) :
    ∑ y ∈ S, W J cap (fun _ => z) y x ≤ cap x + (if x = z then L else 0) := by
  by_cases he : x = z
  · subst x
    rw [anchor_column J cap hz,if_pos rfl]
    linarith
  rw [column J cap _ hx,if_neg he]
  simp [Ne.symm he]

theorem overflow_sum (hz : z ∈ S)
    (h : ∑ y ∈ S.erase z, excess J cap y ≤ cap z - J z + L) :
    ∑ y ∈ S, J y ≤ (∑ y ∈ S, cap y) + L := by
  have hrow : (∑ y ∈ S, J y) =
      ∑ y ∈ S, ∑ x ∈ S, W J cap (fun _ => z) y x :=
    sum_congr rfl fun _ hy => (row J cap (fun _ => z) hy hz).symm
  rw [hrow,sum_comm]
  apply (sum_le_sum (overflow J cap hz h)).trans
  simp [sum_add_distrib,sum_ite_eq',hz]

#print axioms overflow_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route
