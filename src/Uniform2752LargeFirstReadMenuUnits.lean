import Uniform2752LargeFirstReadMenuQuote
import Uniform2752LargeFirstReadMiddleMenu
import Uniform2752LargeFirstReadBeforeMenu
import Uniform2752RetainedMenuRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board
open Retained Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)

def menuTerms (s : ℕ) := Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s

theorem direct_density (w : Path) (e j : ℕ) (b : Bool) (s : ℕ) (hi : s < 36) :
    density w j menuTerms (tenPrices e j b) s (s,siteD w s) = Recorded.alpha e j b s 0 ∧
    density w j menuTerms (tenPrices e j b) s (s+1,siteO w s) = Recorded.alpha e j b s 1 := by
  simp only [density,if_pos hi]
  exact ⟨port_price w s (tenPrices e j b s) (.inl false) trivial,port_price w s (tenPrices e j b s) (.inl true) trivial⟩

theorem middle_physical (w : Path) (e j : ℕ) (b : Bool) (s : ℕ)
    (lo : j < s) (hi : s < 36) (h : Recorded.Selection e j b s) :
    pointMenu w j s TK (menuTerms s) (Recorded.spot e j b)
      (density w j menuTerms (tenPrices e j b) s) (Recorded.fee e j b s) := by
  obtain ⟨d,o⟩ := direct_density w e j b s hi
  refine middle_menu w j s lo hi TK (menuTerms s) (Recorded.spot e j b)
    (Recorded.cellQuote e j b s) (quote_nn e j b s) (spot_nn e j b) (cell_quote w e j b s)
    _ (fun i => Recorded.alpha e j b s (2+i.val)) _
    (density_nn w j menuTerms _ (ten_nn e j b) s) (fee_nn e j b s) ?_
    h.total (by rw [d]; exact h.direct) (by rw [o]; exact h.other) h.marked
  intro x hx
  rw [density,if_pos hi]
  exact port_price w s (tenPrices e j b s) (.inr x) hx

structure BeforePrices (e j : ℕ) (b : Bool) (s : ℕ) : Prop where
  total : Recorded.spot e j b s + Recorded.spot e j b (s+1) ≤ Recorded.fee e j b s
  direct : Recorded.spot e j b s ≤ Recorded.fee e j b s * Recorded.alpha e j b s 0
  other : Recorded.spot e j b (s+1) ≤ Recorded.fee e j b s * Recorded.alpha e j b s 1

theorem before_physical (w : Path) (e j : ℕ) (b : Bool) (s : ℕ)
    (lo : s < j) (hi : s < 36) (h : BeforePrices e j b s) :
    pointMenu w j s TK (menuTerms s) (Recorded.spot e j b)
      (density w j menuTerms (tenPrices e j b) s) (Recorded.fee e j b s) := by
  obtain ⟨d,o⟩ := direct_density w e j b s hi
  exact before_menu w j s lo TK (menuTerms s) _ _ _ (density_nn w j menuTerms _ (ten_nn e j b) s)
    (fee_nn e j b s) h.total (by rw [d]; exact h.direct) (by rw [o]; exact h.other)

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff Donor Contacts.Sieve Contacts.Sieve.Columns.Fanout
namespace Board
open Retained Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)

theorem menu_units (x y z h : ℕ) (le : (x+y)*2^72 + z ≤ h) :
    (x : ℚ)/65536 + (y : ℚ)/65536 + (z : ℚ)/2^88 ≤ (h : ℚ)/2^88 := by
  have bound : ((x : ℚ)+y)*2^72 + z ≤ h := by exact_mod_cast le
  calc
    _ = (((x : ℚ)+y)*2^72 + z)/2^88 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right bound (by norm_num)

theorem direct_units (x a h : ℕ) (le : x*2^72*2^25 ≤ h*a) :
    (x : ℚ)/65536 ≤ (h : ℚ)/2^88 * ((a : ℚ)/2^25) := by
  have bound : (x : ℚ)*2^72*2^25 ≤ (h : ℚ)*a := by exact_mod_cast le
  rw [div_mul_div_comm]
  calc
    _ = (x : ℚ)*2^72*2^25 / (2^88 * 2^25) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right bound (by norm_num)

theorem before_prices (e j : ℕ) (b : Bool) (s : ℕ)
    (h : Recorded.preCheck e j b s = true) : BeforePrices e j b s := by
  simp only [Recorded.preCheck,decide_eq_true_eq] at h
  refine ⟨?_,direct_units _ _ _ h.2.1,direct_units _ _ _ h.2.2⟩
  have le := menu_units (Recorded.dated e j b s) (Recorded.dated e j b (s+1)) 0
    ((Recorded.price e j b).price s) (by rw [add_zero,add_mul]; exact h.1)
  simpa only [Nat.cast_zero,zero_div,add_zero,Recorded.spot,Recorded.fee] using le

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
