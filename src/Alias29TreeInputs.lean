import Alias29TreeHash
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
def CODE_run_chain := unpack 32 45 Sections.CODE_run_chain

namespace Sr
/-- Address of instruction `i` of a routine at `b`. -/
abbrev ad (b : Word) (i : Nat) : Word := b + BitVec.ofNat 64 (4 * i)

end Sr
end Alias29.Images.FieldTree
