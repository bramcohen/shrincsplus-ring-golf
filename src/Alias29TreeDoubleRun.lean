import Alias29TreeDouble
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
def dblMask := 15
def dblC0 := unpack 32 4 Sections.CODE_KG_dbl
def dblC1 := (unpack 32 36 Sections.CODE_KG_dbl).drop 5 |>.take 24
def dblC2 := (unpack 32 36 Sections.CODE_KG_dbl).drop 30
structure DoubleAt (image : Image) (E : TreeEnt) : Prop where
 hout_nodem : CodeAt image E.hout_nodem CODE_hout_nodem
 dbl_s0 : CodeAt image (E.dbl + 0x0#64) dblC0
 dbl_s1 : CodeAt image (E.dbl + 0x14#64) dblC1
 dbl_c1 : CallAt image (E.dbl + 0x74#64) E.hout_nodem
 dbl_s2 : CodeAt image (E.dbl + 0x78#64) dblC2
def dbA : List (BitVec 32) := (dblC0.drop 0).take 4
def dbB : List (BitVec 32) := (dblC1.drop 0).take 22
def dbC : List (BitVec 32) := (dblC1.drop 23).take 1
def dbD : List (BitVec 32) := (dblC2.drop 0).take 5
shrincs_block dbAS := symRun {} dbA 0x1000#64 30
shrincs_block dbBS := symRun { noAlias := true } dbB 0x1000#64 60
shrincs_block dbCS := symRun {} dbC 0x1000#64 30
shrincs_block dbDS := symRun {} dbD 0x1000#64 30
section
variable {image : Image} {T : TreeEnt} (hT : DoubleAt image T)
include hT
end
end Alias29.Images.FieldTree
