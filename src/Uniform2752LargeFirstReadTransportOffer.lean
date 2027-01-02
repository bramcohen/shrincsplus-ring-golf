import Uniform2752LargeFirstReadTransportCell
import Uniform2752LargeFirstReadMenuDensity
import Uniform2752LargeFirstReadPaidSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open Contacts.Sieve.Columns Contacts.Sieve.Columns.Fanout Retained
namespace Board

open Fanout Uniform2752InteriorBandTariff

theorem offer_bound (w : Path) (j : ℕ) (T : ℕ → Terms) (A : ℕ → Prices)
    (v : Interval) (s : ℕ) (g : Bool) (hi : s < 36) (reach : reaches s g v)
    (nn : ∀ i, 0 ≤ A s i) :
    offer (menuDomain w j T) (density w j T A) v s ≤
      gross (A s) g (v.start-s) ((wireTarget w).relative v.start v.src (v.start-s)) := by
  have lo : (if g then 9 else 10 : ℕ) ≤ v.start-s := by
    have h := reach.1
    omega
  unfold offer
  simp only [menuDomain,if_pos hi,increment,density]
  change 2048 * (∑ y ∈ portSet w s, portPrice w s (A s) y * (pointLeg v y).delta) ≤ _
  rw [port_sum w s (A s) (fun y => (pointLeg v y).delta),mul_sum,gross_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (openPort s) univ)
    (fun p _ _ => mul_nonneg (nn _) (Fanout.nonneg _ _ _ p)))
  refine sum_le_sum fun p hp => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (port_delta w v s g lo p (mem_filter.mp hp).2) (nn _)

#print axioms offer_bound
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
