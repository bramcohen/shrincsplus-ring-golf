import Uniform2752LargeFirstReadDirectPair
import Uniform2752LargeFirstReadPointMenu

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Uniform2752InteriorBandTariff
open Donor
namespace Board

theorem before_menu (w : Path) (j s : ℕ) (lt : s < j) (K : Consts) (T : Terms)
    (P : ℕ → ℚ) (a : ℕ × ℕ → ℚ) (v : ℚ)
    (ha : ∀ z, 0 ≤ a z) (hv : 0 ≤ v)
    (both : P s + P (s+1) ≤ v)
    (left : P s ≤ v * a (s,siteD w s))
    (right : P (s+1) ≤ v * a (s+1,siteO w s)) :
    pointMenu w j s K T P a v := by
  intro R
  have ne : (s,siteD w s) ≠ (s+1,siteO w s) := by simp
  have free (i : Bool) : pricePick K T (.inl i) = 1 := rfl
  rw [Refresh.menu,if_pos lt,sum_insert (by simp),sum_insert (by simp),sum_empty,add_zero]
  simp only [pickSites,free,one_mul,prod_singleton]
  exact direct_pair _ _ ne (fun u => P u.1) a v hv ha both left right R

#print axioms before_menu
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
