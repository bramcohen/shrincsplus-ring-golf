import Uniform2754ChainRepairGapTrimQuote
import Uniform2754ChainRepairPhysicalPartition
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Return.OrbitBill

theorem settle (e : ℕ) (p : ℕ → Fin 9 → ℚ) (gap : ℕ → ℚ)
    (cover : ∀ j,26≤j → j<44 → ∀ m,piece k (e+1) j m ≤ p j m)
    (openGap : ∀ j,26≤j → j<34 → occurrenceCost (partialAt j 11) k (e+1) ≤ gap j)
    (total : endpointWeight k e * lastPart (fun j => (∑ m,p j m) + if j<34 then gap j else 0) ≤
      (allocation k.val (e+1)).late/(2:ℚ)^20) : EndpointQuote k e := by
  refine payLate k e _ ?_ total
  intro j lo hi
  rw [partition]
  refine add_le_add (sum_le_sum fun m _ => cover _ lo hi m) ?_
  split
  · exact openGap j lo (by omega)
  exact le_rfl

#print axioms settle
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

