import Uniform2754ChainRimIdle
import Uniform2754ChainRimEarly
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated


open Bands
variable {g : H → Status} {u : ℕ} {E G : Type} [Fintype E] [Fintype G] [DecidableEq G]


variable [DecidableEq D] [DecidableEq E]
    (h : Clear g r b) (B : Finset G)
    (x : Side (D ⊕ E) (↥(Assignment.common r b)) (↥(Assignment.extra r b)) B)


local notation "row0" => (Assignment.pack B x)
local notation "ts" => (later h row0)
local notation "idle0" => (rest (Function.Embedding.trans (Prod.fst x) (pool h)) ts)




def high (g : H → Status) (r : H → Choice) (b : H → Run) (j : darkLabels g r b) :=
  if endUnits (status g r b j.val) = 8 then (1:ℕ) else 0




end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
