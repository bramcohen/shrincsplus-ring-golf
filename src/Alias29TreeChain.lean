import Alias29TreeHash
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
def CODE_run_chain := unpack 32 45 Sections.CODE_run_chain
private def rcBlk0     : List (BitVec 32) := CODE_run_chain.take 1
private def rcBlkSetup : List (BitVec 32) := (CODE_run_chain.drop 1).take 15
private def rcBlkChk7  : List (BitVec 32) := (CODE_run_chain.drop 16).take 1
private def rcBlkSet241 : List (BitVec 32) := (CODE_run_chain.drop 17).take 1
private def rcBlkInitW0 : List (BitVec 32) := (CODE_run_chain.drop 18).take 4
private def rcBlkPre   : List (BitVec 32) := (CODE_run_chain.drop 22).take 5
private def rcBlkPost  : List (BitVec 32) := (CODE_run_chain.drop 28).take 13
private def rcBlkFin   : List (BitVec 32) := (CODE_run_chain.drop 41).take 3
shrincs_block rcSym0      := symRun {} rcBlk0      0x1000#64 4
shrincs_block rcSymSetup  := symRun {} rcBlkSetup  0x1000#64 20
shrincs_block rcSymChk7   := symRun {} rcBlkChk7   0x1000#64 4
shrincs_block rcSymSet241 := symRun {} rcBlkSet241 0x1000#64 4
shrincs_block rcSymInitW0 := symRun {} rcBlkInitW0 0x1000#64 8
shrincs_block rcSymPre    := symRun {} rcBlkPre    0x1000#64 8
shrincs_block rcSymPost   := symRun {} rcBlkPost   0x1000#64 20
shrincs_block rcSymFin    := symRun {} rcBlkFin    0x1000#64 8
end Alias29.Images.FieldTree
