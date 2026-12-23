import Uniform2754LightGroupMenu
import Uniform2754LightMenuFit

/-! UNTESTED. With neutral bases the rounded requirement of a terminal
window is independent of all occupancy exponents. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
set_option maxHeartbeats 2600000
namespace FitMenu

theorem neutral_need (q : ℕ) (p : Menu) (neutral : ∀ g, ∀ j < 4, p g j = S)
    (L : Bool → Window → ℕ) (h : Bool) (w : Window) (hw : domain q w) :
    need q (4000 * 2^144) p (fun b v => L b v * H q) h w = groupPrice (L h w) := by
  have size : w.k+w.x+w.y+w.z ≤ q := hw.1
  have power : w.k+(w.x+(w.y+(w.z+(q-w.k-w.x-w.y-w.z)))) = q := by omega
  let a := 2^144 * S^q
  have pos : 0 < a := by unfold a S; positivity
  have den : factor q (4000 * 2^144) p h w = 4000 * a := by
    simp only [factor, neutral _ 0 (by decide), neutral _ 1 (by decide),
      neutral _ 2 (by decide), neutral _ 3 (by decide), mul_assoc]
    simp only [← pow_add, power, a]
  have num : L h w * H q = L h w * 2^20 * a := by unfold H a; ring
  have cmp (n : ℕ) :
      need q (4000 * 2^144) p (fun b v => L b v * H q) h w ≤ n ↔
        groupPrice (L h w) ≤ n := by
    simp only [need, den, num, groupPrice]
    simp only [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by positivity : 0 < 4000*a),
      Nat.div_lt_iff_lt_mul (by decide : 0 < 4000)]
    have key : ∀ X M : ℕ, X*a + 4000*a - 1 < M*a ↔ X + 3999 < M := by
      intro X M
      constructor
      · intro H
        by_contra Hn
        have := Nat.mul_le_mul_right a (show M ≤ X+3999 by omega)
        rw [Nat.add_mul] at this
        omega
      · intro H
        have := Nat.mul_le_mul_right a (show X+4000 ≤ M by omega)
        rw [Nat.add_mul] at this
        omega
    have e : n.succ*(3999*a+a) = (n.succ*4000)*a := by ring
    have k := key (L h w*2^20) (n.succ*4000)
    omega
  exact le_antisymm ((cmp _).mpr le_rfl) ((cmp _).mp le_rfl)

#print axioms neutral_need
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
