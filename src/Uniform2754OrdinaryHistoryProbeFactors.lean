import Uniform2754OrdinaryHistoryProbeMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
structure Factors where
 block : (i : Fin 11) → Site → Bits 4 → Fin (radix i.val) → ℚ
 last : Site → PhysicalRanks.Column → ℚ
namespace Factors
variable (F : Factors) (k : Fin 3)
def factorsAt (c : Core k) (u : Vector11) (z : PhysicalRanks.Column) :=
 (∏ i,F.block i ((routeOf k c).site (4*i.val)) (letter k i c) (u i)) *
  F.last ((routeOf k c).site 44) z
def amount (a : Ticket) :=
 factorsAt F k (draw k a).1 (draw k a).2.1 (draw k a).2.2.1
end Factors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
