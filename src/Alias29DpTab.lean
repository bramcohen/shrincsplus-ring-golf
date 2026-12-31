import Alias29DpMath
namespace Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
private def dpI : List (BitVec 32) := CODE_build_dp0_only.take 6
private def dpA' : List (BitVec 32) := (CODE_build_dp0_only.drop 6).take 4
private def dpB : List (BitVec 32) := (CODE_build_dp0_only.drop 10).take 1
private def dpC : List (BitVec 32) := (CODE_build_dp0_only.drop 11).take 8
private def dp0 : List (BitVec 32) := (CODE_build_dp0_only.drop 19).take 5
private def dp1 : List (BitVec 32) := (CODE_build_dp0_only.drop 24).take 5
private def dp2 : List (BitVec 32) := (CODE_build_dp0_only.drop 29).take 5
private def dp3 : List (BitVec 32) := (CODE_build_dp0_only.drop 34).take 5
private def dpS : List (BitVec 32) := (CODE_build_dp0_only.drop 39).take 4
private def dpK : List (BitVec 32) := (CODE_build_dp0_only.drop 43).take 3
shrincs_block dpIs := symRun {} dpI 0x1000#64 30
shrincs_block dpAs := symRun {} dpA' 0x1000#64 30
shrincs_block dpBs := symRun {} dpB 0x1000#64 30
shrincs_block dpCs := symRun {} dpC 0x1000#64 30
shrincs_block dp0s := symRun {} dp0 0x1000#64 30
shrincs_block dp1s := symRun {} dp1 0x1000#64 30
shrincs_block dp2s := symRun {} dp2 0x1000#64 30
shrincs_block dp3s := symRun {} dp3 0x1000#64 30
shrincs_block dpSs := symRun {} dpS 0x1000#64 30
shrincs_block dpKs := symRun {} dpK 0x1000#64 30
section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState)
include hc
end
end Alias29.Images.Dp
