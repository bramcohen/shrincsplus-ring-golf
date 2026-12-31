import Uniform2754OrdinaryHistoryDrawBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X] {q z : ℕ}
 {r : H → Choice} {b : H → Run} {w : Path} {m : Paired.Mask} {d : Fin 4}
 {Z : H → Finset X} {P : Finset (H → X)} {p : X → Path}
variable {u : ℕ} {key : X → Fin u} {S V L : H → Finset X}
 {g : H → Status} {M A N : H → ℚ}
def names (U : Finset H) (v : H → Status) (o : Bids H) (j : H) :=
 if j ∈ U then Status.pending else pairStatus (v j) (o.1 j) (o.2 j)
omit [Fintype H] [DecidableEq X] in
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
