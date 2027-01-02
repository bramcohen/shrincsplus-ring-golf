import Uniform2752LargeFirstReadMiddlePhysical
import Uniform2752RetainedMenuRows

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

#print axioms menu_units
#print axioms direct_units
#print axioms before_prices
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
