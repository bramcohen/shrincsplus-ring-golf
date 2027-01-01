import VerifierLayerCode
import CoverageRun

set_option debug.skipKernelTC false

/-! Check the reconstructed sibling, save it for the first parent
and test coverage. The verifier replaces the coverage routine's RET
with a branch to the plain chains. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

shrincs_block load := symRun {} (part 134 7) 8712 7
shrincs_block restore := symRun {} (part 141 7) 8740 7
shrincs_block test := symRun {} (part 148 4) 8768 4
shrincs_block stopHigh := symRun {} (part 152 3) 8784 3
shrincs_block save := symRun { noAlias := true } (part 155 8) 8796 8
shrincs_block testCover := symRun {} (part 182 1) 8904 1
shrincs_block stopCover := symRun {} (part 183 3) 8908 3

theorem inlineAt : CodeAt image 8828 (VerifyCoverage.code.take 19) := partAt 163 19 (by decide)

#print axioms load
#print axioms restore
#print axioms save
#print axioms inlineAt
end Alias29.U2752.Verifier.LayerCheck
