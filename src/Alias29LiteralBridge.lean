import Alias29CostLiteral
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
structure LiteralProof (k : Fin 3) (i : Fin 28) : Prop where
 fits : baseFits (Event.width k) (i.val+1)
 values : Integer.finishAt (Event.width k) (i.val+1) 0 = (literal k.val i.val).1 ∧
          Integer.finishAt (Event.width k) (i.val+1) 16 = (literal k.val i.val).2
def CheckedTable := ∀ k i, LiteralProof k i
end
end Short2755.Primary.RootGame.Alias29.Reentry
