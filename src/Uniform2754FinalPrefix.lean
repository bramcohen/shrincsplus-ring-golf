import Uniform2754OrdinaryHistoryOmitWhole
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ} {g : H → Status}
 {F G : Paired.Local H}
def PrefixStep (u k b : ℕ) (Q : Paired.Local H) (i s : Bool) (g : H → Status) :=
 avg fun f => keepFee u b k (stencil b f) defer (fun _ => Q) i s g
structure Envelope (u k : ℕ) (d : Fin 4) (C : RowCost H) where
 price : ℕ → Paired.Local H
 exit : ∀ i s v, domain 7 v → unique v →
  (avg fun f => exitKept u k d C f i v) ≤ price 7 i s v
 step : ∀ b, b < 7 → ∀ i s v, domain b v → unique v →
  PrefixStep u k b (price (b+1)) i s v ≤ price b i s v
variable {d : Fin 4} {C : RowCost H} (E : Envelope u k d C)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
