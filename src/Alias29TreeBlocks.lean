import Alias29TreeCommon
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 4400
set_option maxHeartbeats 135000
variable {m : Mode} {s : MachineState}
def segment (i j : Nat) := window Sections.CODE_ht_tree i j
shrincs_block b0 := symRun {noAlias:=true} (segment 0 20) 4096#64 24
shrincs_block b20 := symRun {noAlias:=true} (segment 20 3) 4096#64 24
shrincs_block b23 := symRun {noAlias:=true} (segment 23 4) 4096#64 24
shrincs_block b27 := symRun {noAlias:=true} (segment 27 5) 4096#64 24
shrincs_block b33 := symRun {noAlias:=true} (segment 33 1) 4096#64 24
shrincs_block b40 := symRun {noAlias:=true} (segment 40 2) 4096#64 24
shrincs_block b43 := symRun {noAlias:=true} (segment 43 7) 4096#64 24
shrincs_block b51 := symRun {noAlias:=true} (segment 51 5) 4096#64 24
shrincs_block b57 := symRun {noAlias:=true} (segment 57 13) 4096#64 24
shrincs_block b70 := symRun {noAlias:=true} (segment 70 3) 4096#64 24
shrincs_block b74 := symRun {noAlias:=true} (segment 74 12) 4096#64 24
shrincs_block lp := symRun {} ((unpack 32 7 Sections.CODE_leaf_pos).take 6) 4096#64 10
end Alias29.Images.Tree
