import Uniform2752LargeFirstReadMenuUnits
import Uniform2752LargeFirstReadLateMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board
open Retained Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)

theorem late_physical (w : Path) (e j : ℕ) (b : Bool) (s : ℕ)
    (lo : j < s) (late : 36 ≤ s) (hi : s < 44)
    (h : Recorded.lateCheck e j b s = true) :
    pointMenu w j s TK (menuTerms s) (Recorded.spot e j b)
      (density w j menuTerms (tenPrices e j b) s) (Recorded.fee e j b s) := by
  simp only [Recorded.lateCheck,decide_eq_true_eq] at h
  let r := Recorded.latePeak e j b s
  have pos : 0 < r := h.1
  have small : r ≤ 65536 := h.2.1
  have pr : 0 < (r : ℚ)/65536 := div_pos (Nat.cast_pos.mpr pos) (by norm_num)
  have le : (r : ℚ)/65536 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast small
  refine unrestricted w j s TK (menuTerms s) _ _ _ (spot_nn e j b)
    (density_nn w j menuTerms _ (ten_nn e j b) s) (fee_nn e j b s)
    (density_late w j menuTerms _ s late) ?_
  refine (late_total w j s lo late TK (menuTerms s) _ (spot_nn e j b) _ pr le ?_).trans ?_
  · intro A ha y hy
    have date := (complete_inside ha hy).1
    have cap : Recorded.dated e j b (s+2+y.1) ≤ r :=
      Recorded.firstWindow_le _ (s+1) (44-s) _ (by omega) (by omega)
    unfold Recorded.spot
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cap) (by norm_num)
  have bill := Contacts.EndTree.fee_le (2^88) 65536 (44-s) r (by decide) (by decide) pos
  push_cast at bill
  exact (add_le_add_right bill _).trans (menu_units _ _ _ _ h.2.2)

theorem physical_menu (w : Path) (e j : ℕ) (b : Bool)
    (side : Recorded.sideCheck e j b = true)
    (mid : ∀ s, j < s → s < 36 → Recorded.Selection e j b s)
    (hj : j < 36) (s : ℕ) (ne : s ≠ j) (hi : s < 44) :
    pointMenu w j s TK (menuTerms s) (Recorded.spot e j b)
      (density w j menuTerms (tenPrices e j b) s) (((Recorded.price e j b).rates 1).price s) := by
  have h := Recorded.side_spec side
  by_cases early : s < j
  · exact before_physical w e j b s early (by omega) (before_prices e j b s (h.2.1 s early))
  have lo : j < s := by omega
  by_cases first : s < 36
  · exact middle_physical w e j b s lo first (mid s lo first)
  exact late_physical w e j b s lo (by omega) hi (h.2.2 s (by omega) hi)

#print axioms late_physical
#print axioms physical_menu
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
