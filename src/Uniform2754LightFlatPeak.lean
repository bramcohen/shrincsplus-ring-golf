import Uniform2754LightCapField

/-! UNTESTED. A common denominator lets the evaluator take the maximum before rounding. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

def flatPeak (q D : ℕ) (f : Bool → Window → ℕ) (g t : ℕ) :=
  let v := D * S^q
  (liveField f q g t + v - 1) / v

theorem flatPeak_eq (q D : ℕ) (p : Menu) (f : Bool → Window → ℕ)
    (neutral : ∀ g, ∀ j < 4, p g j = S) (g t : ℕ) (hg : g < 6) (ht : t < 64) :
    flatPeak q D f g t = fit q D p f g (4+t) := by
  have den (h : Bool) (w : Window) (hw : domain q w) : factor q D p h w = D * S^q := by
    have size : w.k+w.x+w.y+w.z ≤ q := hw.1
    have power : w.k+(w.x+(w.y+(w.z+(q-w.k-w.x-w.y-w.z)))) = q := by omega
    simp only [factor, neutral _ 0 (by decide), neutral _ 1 (by decide),
      neutral _ 2 (by decide), neutral _ 3 (by decide), mul_assoc]
    simp only [← pow_add, power]
  have cmp (a : ℕ) : flatPeak q D f g t ≤ a ↔ fit q D p f g (4+t) ≤ a := by
    rw [fit_tag_le_iff]
    by_cases zero : D * S^q = 0
    · exact iff_of_true (by simp [flatPeak, zero])
        (fun h w hw _ _ => Or.inl ((den h w hw).trans zero))
    have pos := Nat.pos_of_ne_zero zero
    simp only [flatPeak]
    rw [liveField_eq _ _ _ _ hg ht]
    have round (n : ℕ) : (n + D*S^q - 1) / (D*S^q) ≤ a ↔ n ≤ a * (D*S^q) := by
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
      omega
    rw [round, field_le]
    constructor
    · intro ok h w hw group slot
      rw [den h w hw]
      exact Or.inr (ok h w hw group slot)
    · intro ok h w hw group slot
      have paid := ok h w hw group slot
      rw [den h w hw] at paid
      exact paid.resolve_left zero
  exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

#print axioms flatPeak_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
