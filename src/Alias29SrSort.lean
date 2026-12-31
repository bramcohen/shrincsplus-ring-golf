import Alias29TreeChain
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrSort
namespace Alias29.Images.FieldTree.Sr
end Alias29.Images.FieldTree.Sr
end E1SrSort
section E1SrBase
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base
def CODE_sort : List (BitVec 32) := [
 0x003c9613#32, 0x10060c63#32, 0x00050293#32, 0x00c50333#32, 0x00d2b023#32, 0x01868693#32, 0x00828293#32, 0xfe62eae3#32, 0x00800713#32, 0x08c77e63#32, 0x00000293#32, 0x00e287b3#32,
 0x00c7e463#32, 0x00060793#32, 0x00e78833#32, 0x00c86463#32, 0x00060813#32, 0x00550333#32, 0x00558e33#32, 0x00080293#32, 0x010586b3#32, 0x00f503b3#32, 0x00038793#32, 0x01050833#32,
 0x00033e83#32, 0x0003bf03#32, 0x02f37863#32, 0x0303f063#32, 0x000eb883#32, 0x000f3f83#32, 0x01f8ea63#32, 0x01f89e63#32, 0x008eb883#32, 0x008f3f83#32, 0x011fe863#32, 0x01de3023#32,
 0x00830313#32, 0x00c0006f#32, 0x01ee3023#32, 0x00838393#32, 0x008e0e13#32, 0xfade6ee3#32, 0xf8c2e2e3#32, 0x00050293#32, 0x00058513#32, 0x00028593#32, 0x00171713#32, 0xf69ff06f#32,
 0x00000893#32, 0x00c50633#32, 0xff860613#32, 0x00100f93#32, 0x030f9f93#32, 0x04c57463#32, 0x00053e83#32, 0x00853f03#32, 0x00850513#32, 0x000eb283#32, 0x000f3303#32, 0xfe6294e3#32,
 0x008eb283#32, 0x008f3303#32, 0xfc629ee3#32, 0x00100893#32, 0x010eb283#32, 0x01f2e2b3#32, 0x005eb823#32, 0x010f3283#32, 0x01f2e2b3#32, 0x005f3823#32, 0xfbdff06f#32, 0x00008067#32]
end Alias29.Images.FieldTree.Sr
end E1SrBase
section E1SrSortBlk
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
abbrev ss (i n : Nat) : List (BitVec 32) := (CODE_sort.drop i).take n
shrincs_block bA := symRun {} (ss 0 2) 0x1000#64 9
shrincs_block bB := symRun {} (ss 2 2) 0x1000#64 2
shrincs_block bF := symRun {} (ss 4 4) 0x1000#64 9
shrincs_block bG := symRun {} (ss 8 1) 0x1000#64 1
shrincs_block bP := symRun {} (ss 9 1) 0x1000#64 9
shrincs_block bP2 := symRun {} (ss 10 1) 0x1000#64 1
shrincs_block bR1 := symRun {} (ss 11 2) 0x1000#64 9
shrincs_block bR2 := symRun {} (ss 13 1) 0x1000#64 1
shrincs_block bR3 := symRun {} (ss 14 2) 0x1000#64 9
shrincs_block bR4 := symRun {} (ss 16 1) 0x1000#64 1
shrincs_block bR5 := symRun {} (ss 17 7) 0x1000#64 7
shrincs_block bS1 := symRun {} (ss 24 3) 0x1000#64 9
shrincs_block bS2 := symRun {} (ss 27 1) 0x1000#64 9
shrincs_block bS3 := symRun {} (ss 28 3) 0x1000#64 9
shrincs_block bS4 := symRun {} (ss 31 1) 0x1000#64 9
shrincs_block bS5 := symRun {} (ss 32 3) 0x1000#64 9
shrincs_block bL := symRun {} (ss 35 3) 0x1000#64 3
shrincs_block bQ := symRun {} (ss 40 2) 0x1000#64 9
shrincs_block bRt := symRun {} (ss 38 4) 0x1000#64 9
shrincs_block bE := symRun {} (ss 42 1) 0x1000#64 9
shrincs_block bW := symRun {} (ss 43 5) 0x1000#64 5
shrincs_block bT0 := symRun {} (ss 48 5) 0x1000#64 5
shrincs_block bT1 := symRun {} (ss 53 1) 0x1000#64 9
shrincs_block bT2 := symRun {} (ss 54 6) 0x1000#64 9
shrincs_block bT3 := symRun {} (ss 60 3) 0x1000#64 9
shrincs_block bT4 := symRun { noAlias := true } (ss 63 8) 0x1000#64 8
variable {image : Image} {b : Word}
macro "sr_c" : tactic => `(tactic| first | exact cU _ _ | exact cV _ _ | exact cE _ _ | exact cN _ _)
end Alias29.Images.FieldTree.Sr
end E1SrSortBlk
