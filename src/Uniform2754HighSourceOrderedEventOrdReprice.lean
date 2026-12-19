import Uniform2754HighSourceOrderedEventFwd
import Uniform2754HighSourceOrderedEventCk4
/-!
The ordinary bond weight (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names (`rep*`).

`rep_bond_weight` : for rates with `F t = (q * r t + F (t + 1)) ^ 2` and `q * r t + F (t + 1) ≤ 1`, the weight of an ordinary pair,
`pp t * (1 + b t)` with `b t = max ((q * r t + F (t + 1))⁻¹ - 1) 0` as in the row files, equals `F (t + 1) / F t`.
`rep_bond_weight_row` : the same for a row `F = Frow w` and `t < 46`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem rep_bond_weight {q : ℚ} {r F : ℕ → ℚ} (hr : RatesOK q r F) (t : ℕ)
    (hrec : F t = (q * r t + F (t + 1)) ^ 2) (hk1 : q * r t + F (t + 1) ≤ 1) :
    pp q r F t * (1 + max ((q * r t + F (t + 1))⁻¹ - 1) 0) = F (t + 1) / F t := by
  have hκ0 : q * r t + F (t + 1) ≠ 0 := hr.hκ t
  have hκpos : 0 < q * r t + F (t + 1) := lt_of_le_of_ne (hr.hκ0 t) (Ne.symm hκ0)
  have hge : 0 ≤ (q * r t + F (t + 1))⁻¹ - 1 := by
    rw [sub_nonneg, ← one_div, le_div_iff₀ hκpos]
    linarith
  rw [max_eq_left hge]
  unfold pp
  rw [hrec]
  field_simp
  ring

theorem rep_bond_weight_row (w : ℕ → ℚ) (q : ℚ) (r : ℕ → ℚ) (hw : ∀ t, w t = q * r t)
    (hw0 : ∀ t, 0 ≤ w t) (h46 : 0 < w 46) {t : ℕ} (ht : t < 46)
    (hk1 : q * r t + Frow w (t + 1) ≤ 1) :
    pp q r (Frow w) t * (1 + max ((q * r t + Frow w (t + 1))⁻¹ - 1) 0) = Frow w (t + 1) / Frow w t := by
  have hr := ratesOK_row w q r hw hw0 h46
  have hrec : Frow w t = (q * r t + Frow w (t + 1)) ^ 2 := by
    rw [Frow_rec w ht, hw t]
  exact rep_bond_weight hr t hrec hk1

#print axioms rep_bond_weight
#print axioms rep_bond_weight_row
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
