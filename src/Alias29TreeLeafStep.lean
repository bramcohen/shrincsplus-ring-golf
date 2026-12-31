import Alias29TreeLeafBase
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
def lfB : List (BitVec 32) := (CODE_ht_leaf_s1.drop 0).take 6
def lfC : List (BitVec 32) := (CODE_ht_leaf_s1.drop 6).take 12
def lfE : List (BitVec 32) := (CODE_ht_leaf_s3.drop 0).take 1
def lfG : List (BitVec 32) := (CODE_ht_leaf_s3.drop 1).take 4
shrincs_block lfBSym := symRun {} lfB 0x1000#64 30
shrincs_block lfCSym := symRun { noAlias := true } lfC 0x1000#64 30
shrincs_block lfDSym := symRun { noAlias := true } CODE_ht_leaf_s2 0x1000#64 30
shrincs_block lfESym := symRun {} lfE 0x1000#64 30
shrincs_block lfGSym := symRun {} lfG 0x1000#64 30
def lfArg : List (BitVec 32) := (CODE_ht_leaf.drop 26).take 7
shrincs_block lfArgSym := symRun {} lfArg 0x1000#64 30
shrincs_block lfNextSym := symRun {} (leafC4.take 10) 0x1000#64 30
section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word} {c : Nat}
include hT
end
end Alias29.Images.FieldTree
