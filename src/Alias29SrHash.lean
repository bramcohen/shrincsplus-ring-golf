import Alias29SrSpec
import Alias29TreeDouble
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Startup
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
private def hmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block hmmSym := symRun {} hmmBlk 0x1000#64 24
end Alias29.Images.FieldTree.Sr
