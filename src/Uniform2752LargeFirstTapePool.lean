import Uniform2752LargeFirstHistoryPool

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch Cases Donor Ordering Refresh
open _root_.Alias29.Digest (Ticket)

theorem tape_pool {q : ℕ} {I : Type} (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (r : Ticket) (n : ℕ) (c : Change) (D : Finset I)
    (v : I → Fin q → Tape45 (Event.width k)) (labels : I → Fin 11 → Option (Fin q))
    (weight : I → ℚ) (weight0 : ∀ i ∈ D, 0 ≤ weight i)
    (counts : ∀ i ∈ D, tapeCounts (bundle45 k (v i)) (Event.path k r) t)
    (fits : ∀ i ∈ D, ∀ z, let C := sameSite (bundle45 k (v i)) (Event.path k r) z;
      (∀ l, labels i z = some l → l ∈ freshSet C) ∧
      (labels i z).map (turn C) = compulsory c z ∧
      ∀ l ∈ freshSet C, turn C l ∈ ((p.rates k).law z).support)
    (budget : ∀ x, (∑ i ∈ D with p.compatible k t r (v i) c (labels i) x, weight i) ≤ 1) :
    (∑ i ∈ D, weight i * ∑ u : Pool (Option (Fin q)) Ranks,
        (∏ z, p.directionFee k j t c z (tapeMask (bundle45 k (v i)) (Event.path k r) u z)) *
          p.shiftFactor k q t n) ≤
      (Fintype.card (Pool (Option (Fin q)) Ranks) : ℚ) *
        ∑ x, p.shiftCost k q j t n (Event.path k r) c x := by
  exact pool_histories D (fun i => p.compatible k t r (v i) c (labels i)) weight _
    _ _ (by positivity) (p.shiftCost_nonneg k q j t n (Event.path k r) c) weight0
    (fun i hi => p.direction_charge k j t r (v i) n c (labels i) (counts i hi) (fits i hi)) budget

end Tariff
#print axioms Tariff.tape_pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
