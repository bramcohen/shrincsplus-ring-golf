import Alias29CoverAlias
import Alias29CoverTrail
import Alias29CoverComplete
import Alias29Balance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Finset Contacts Batch Paths Cover
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
def shape (j m : ℕ) : Occurrence := fun k n a r =>
 fullAt j k n a r ∧ ∃ xs,
  Complete (firstFrame k r j) (Event.tapes k a) (j+1) 11 xs ∧ xs.length = m
theorem tiny (k : Fin 3) (n : ℕ) (hn : n ≤ 2) : deepRate k n = 0 := by
 have no (j : Fin 44) (a : Bucket n) (r : Ticket) : ¬deepAt j.val k n a r :=
  fun h => by have := needTriple k a r h; omega
 simp [deepRate,occurrenceCost,Masks.ind,no,avgConst]
#print axioms tiny
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
