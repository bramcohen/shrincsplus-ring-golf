import Uniform2752LargeFirstReadTransportPaying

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

theorem wire_total (w : Path) (e j : ℕ) (b : Bool) (l f : ℕ) (T : ℕ → Terms)
    (v : Interval) (g : Bool) (dest : Reads.target w v g) :
    (∑ s ∈ paying j l f g v, offer (menuDomain w j T)
      (density w j T (tenPrices e j b)) v s) ≤
      (wireCost e j b v.start l f g : ℚ) / 2^25 := by
  by_cases lo : 9 ≤ v.start
  · let S := paying j l f g v
    let n := fun s => v.start-s
    have sub : S.image n ⊆ lags g := by
      intro k hk
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hk
      exact (paying_info hs).2.1
    refine le_trans ?_ (wire_bound w v g dest lo e j b l f)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
      (fun k _ _ => gross_nonneg _ (wire_positive e j b v.start l f k) _ _ _))
    rw [sum_image (paying_injective j l f g v)]
    refine sum_le_sum fun s hs => ?_
    rw [paying_prices e b hs]
    exact offer_bound w j T (tenPrices e j b) v s g (mem_range.mp (mem_filter.mp hs).1)
      (mem_filter.mp hs).2.2.2 (ten_nn e j b s)
  have empty : paying j l f g v = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    have h := (mem_Ico.mp (paying_info hs).2.1).1
    split at h <;> omega
  rw [empty,sum_empty]
  exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

#print axioms wire_total
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
