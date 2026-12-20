import Uniform2754IncompletePrefixSupported
import Uniform2754IncompletePrefixPaidTables
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem

theorem paidOfEnumeration {D : GapData}
    (data : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      SuffixChecks (D j k i) (i.val+1))
    (stored : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      Layout.Stored j k (Nat.succ_pos i.val) (D j k i).moment)
    (fees : ∀ j : Fin 44, inRange j → ∀ k (i : Fin 28), 4 ≤ i.val+1 →
      ∀ s ∈ range (gapLimit (i.val+1) (j.val+1+11)),
        ∃ m ≤ Layout.minAge k (j.val+1), PriceTable (D j k i) (i.val+1) (s+1)
          (Layout.supported m (i.val+1) (s+1))) : Paid D := by
  apply paidOfTables data stored
  intro j hj k i lo s hs
  obtain ⟨m,hm,tab⟩ := fees j hj k i lo s hs
  exact ⟨_,Layout.supportedCover j k _ _ hm,tab⟩

#print axioms paidOfEnumeration
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
