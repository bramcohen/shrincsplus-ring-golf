import Alias29TreeLeafStep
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
def CODE_zeroLoop : List (BitVec 32) := [0x0002b023#32, 0x00828293#32, 0xfe62ece3#32]
shrincs_block zeroLoopSym := symRun {} CODE_zeroLoop 0x1000#64 6
def lfZ := (CODE_ht_leaf.drop 25).take 1
shrincs_block lfZSym := symRun {} lfZ 0x1000#64 30
def lfX : List (BitVec 32) := (CODE_ht_leaf_s5.drop 0).take 11
shrincs_block lfXSym := symRun {} lfX 0x1000#64 30
def lfInit : List (BitVec 32) := CODE_ht_leaf.take 22
shrincs_block lfInitSym := symRun {} lfInit 0x1000#64 30
def lfN : List (BitVec 32) := (leafC4.drop 10).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 13
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30
section
variable {image : Image} {T : TreeEnt} {pad : Word} (hT : TreeLayout image T pad) {F l tree lf sv : Nat} {cb : Word}
include hT
end
end Alias29.Images.FieldTree
