import Uniform2754OrdinaryHistoryOmit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial Partial.Flex.Wide
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {g : H → Status} {z : ℚ}
def lastKept (u k : ℕ) (C : RowCost H) : Strategy H :=
 fun m g r => plainKeep u 8 k (afterwards 7 g defer r) (limitedRow C m g r)
def maskKept (g : H → Status) (u k : ℕ) (f : Fin 4 → Bool) (l m : Mask) (C : RowCost H) :=
 jointSum g u 7 f l defer (kept (b:=7) k l g (afterCost 7 m (lastKept u k C m) g)) /
  (radix 7:ℚ)^Fintype.card H
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
