import Uniform2754ChainRepairPhysicalPiece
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

theorem closed {j : ℕ} (late : 34 ≤ j) :
    occurrenceCost (partialAt j (span j)) k n = 0 := by
  have no (b : Bucket n) (x : Ticket) : ¬partialAt j (span j) k n b x := by
    intro t
    apply t.2
    rw [span,min_eq_right (by omega : 45-j ≤ 11)]
    exact fullHorizon k b x t.1
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem partition (k : Fin 3) (n j : ℕ) :
    occurrenceCost (deepAt j) k n =
    (∑ m,piece k n j m) + if j<34 then occurrenceCost (partialAt j 11) k n else 0 := by
  rw [exactClasses k n j (span j) (span_le j)]
  change (∑ m,piece k n j m) + _ = _
  congr 1
  split
  · rw [span,min_eq_left (by omega : 11 ≤ 45-j)]
  exact closed (by omega)

theorem noTriple {j : ℕ} (lo : 3≤n) (hi : j<44) (first : 1 < Return.floor k j) :
    piece k n j 0 ≤ 0 := by
  rw [piece,Return.OrbitBill.three]
  exact Return.unused k j lo hi (span_le j) (by unfold span;omega) first

end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
