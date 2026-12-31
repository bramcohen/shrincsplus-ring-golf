import Alias29TreeSparseTools
namespace Alias29.Images.FieldTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup Dp
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pk (hashBufRange writeHash_getMem_ne writeHash_getMem_words writeHash_regsPreserved)
open Alias29.Images.Tree (htN below_sp coefBufA coefBufB)
open Alias29.Images.Tree (shl_ofNat)
namespace SparsePad
open FtsOwn
def CODE_open_pad := unpack 32 36 Sections.CODE_open_pad
open SparseAt (addr)
variable {s u v : MachineState} {lf i F k : Nat}
abbrev W (n : Nat) := BitVec.ofNat 64 n
abbrev pc (n : Nat) := Sign.PC_CODE_open_pad + W (4*n)
abbrev cut (i n : Nat) := (CODE_open_pad.drop i).take n
shrincs_block saveB := symRun {} (cut 14 3) (pc 14) 60
shrincs_block checkB := symRun {} (cut 17 2) (pc 17) 60
shrincs_block loadB := symRun {} (cut 19 7) (pc 19) 60
shrincs_block clipB := symRun {} (cut 26 1) (pc 26) 60
shrincs_block nextB := symRun {} (cut 27 2) (pc 27) 60
shrincs_block jumpB := symRun {} (cut 30 1) (pc 30) 60
shrincs_block popB := symRun {} (cut 31 4) (pc 31) 60
shrincs_block startB := symRun {} (cut 6 8) (pc 6) 60
shrincs_block pushB := symRun {} (cut 3 3) (pc 3) 60
shrincs_block entryB := symRun {} (cut 0 2) (pc 0) 60
end SparsePad
end Alias29.Images.FieldTree
