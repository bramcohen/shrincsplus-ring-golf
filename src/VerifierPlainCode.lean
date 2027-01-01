import VerifierLayerCode

set_option debug.skipKernelTC false

/-! One loop trip in the actual plain-chain group. The end of
ChainDigit falls through to two stores and the mask update. -/
namespace Alias29.U2752.Verifier.Plain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

shrincs_block init := symRun {} (part 186 4) 8920 4
shrincs_block load := symRun {} (part 190 21) 8936 21
shrincs_block save := symRun {} (part 250 9) 9176 9

theorem chainAt : CodeAt image 9020 (ChainDigit.code.take 39) := partAt 211 39 (by decide)

#print axioms init
#print axioms load
#print axioms save
#print axioms chainAt
end Alias29.U2752.Verifier.Plain
