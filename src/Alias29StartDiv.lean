import Alias29StartBase
import Alias29Sections
namespace Alias29.Images.Startup
open ShrincsGolfCandidate.S2795.Machine.Base
def CODE_divmod_128_64 := unpack 32 18 Sections.CODE_divmod_128_64
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
private def dm128Init : List (BitVec 32) := CODE_divmod_128_64.take 4
private def dm128Pre  : List (BitVec 32) := (CODE_divmod_128_64.drop 4).take 6
private def dm128Sub  : List (BitVec 32) := (CODE_divmod_128_64.drop 10).take 2
private def dm128Tail : List (BitVec 32) := (CODE_divmod_128_64.drop 12).take 2
private def dm128Fin  : List (BitVec 32) := (CODE_divmod_128_64.drop 14).take 3
shrincs_block dm128InitSym := symRun {} dm128Init 0x1000#64 8
shrincs_block dm128PreSym  := symRun {} dm128Pre  0x1000#64 10
shrincs_block dm128SubSym  := symRun {} dm128Sub  0x1000#64 6
shrincs_block dm128TailSym := symRun {} dm128Tail 0x1000#64 6
shrincs_block dm128FinSym  := symRun {} dm128Fin  0x1000#64 6
end Alias29.Images.Startup
