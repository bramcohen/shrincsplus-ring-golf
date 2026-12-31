import Uniform2754OutsideTripleResidual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
def edge (j : Fin 44) : Prop := j.val = 0 ∨ 32 ≤ j.val
def edgeRow (j : Fin 44) : Rates := fun k i =>
 if edge j ∧ 3 ≤ i.val+1 then occurrenceCost (deepAt j.val) k (i.val+1) else 0
def outsideEdge := ∑ j : Fin 44,tableCost (edgeRow j)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
