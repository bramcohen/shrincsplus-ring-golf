import Uniform2754LightArrivalCaps
import Uniform2754LightArrivalReuse
import Uniform2754LightMenuBill

/-! UNTESTED. The stored predecessor and successor may both overpay. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

theorem tablePair_upper (u q : ℕ) (base : ℕ → Menu) (L : Bool → Window → ℕ)
    (m : ℕ) (hm : m < 6) (prev : Menu)
    (le : ∀ g j, chain u q base L m g j ≤ prev g j)
    (T : Window → ℕ → ℕ → ℕ) (ok : ∀ k ≤ q, arrivalSlice u (6-m) q T k = true)
    (row : ℕ → ℕ) (caps : ∀ k ≤ q, tableCapSlice u (6-m) q (base (m+1)) prev T row k = true)
    (first : Window → ℕ) (ordinary : ℕ → Window → ℕ) (wild : ℕ → ℕ → ℕ) :
    let x := ticketRatio u q first (chain u q base L) ordinary wild (6-m)
    x.1 ≤ tableAmount u (6-m) q prev T (ordinary (5-m)) (wild (5-m)) ∧
    x.2 = 2^192 * advanceUnit u (6-m) q (H q) ∧
    ∀ g j, chain u q base L (m+1) g j ≤ restore (base (m+1)) row g j := by
  dsimp only
  rw [tableAmount_eq u (6-m) q prev T ok, ticketRatio,
    if_neg (show 6-m ≠ 7 by omega), if_neg (show 6-m ≠ 0 by omega),
    show 6-(6-m)=m by omega, show 6-m-1=5-m by omega]
  refine ⟨prefix_mono _ _ _ (ticket_mono le u (6-m) q), rfl, ?_⟩
  rw [← advanceMenu_eq, show 7-(m+1)=6-m by omega]
  exact advance_le_caps u (6-m) q (base (m+1)) _ prev row le
    (capSlice_sound (capSlices_of_table ok caps))

#print axioms tablePair_upper
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
