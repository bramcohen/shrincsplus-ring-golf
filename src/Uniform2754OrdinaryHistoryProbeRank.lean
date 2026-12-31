import Uniform2754OrdinaryHistoryProbeConfig
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option maxHeartbeats 260000
def reticket (a : Ticket) (u : Vector11) : Ticket :=
 (a.1,Paths.splitRanks.symm (u,(Paths.splitRanks a.2).2))
theorem reread (a : Ticket) (u : Vector11) :
  Paths.splitRanks (reticket a u).2 = (u,(Paths.splitRanks a.2).2) :=
 Paths.splitRanks.apply_symm_apply (u,(Paths.splitRanks a.2).2)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
