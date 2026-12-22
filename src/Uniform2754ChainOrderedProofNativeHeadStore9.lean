import Uniform2754ChainOrderedProofNativeShell
import Uniform2754ChainOrderedProofNativeHeadRoll
import Uniform2754ChainOrderedProofNativeHeadBank9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
open Contract
namespace Top9R0
def X := cache 0 Rates9c0.rows
def H := headAt X
theorem ok : X=Ending.sliced 0 := cacheEq 0 Rates9c0.rows
def t0x0 := headPair H 0 0
def t0x1 := headPair H 0 1
def t1x0 := headPair H 1 0
def t0x2 := headPair H 0 2
def t1x1 := headPair H 1 1
def t2x0 := headPair H 2 0
def t0x3 := headPair H 0 3
def t1x2 := headPair H 1 2
def t2x1 := headPair H 2 1
def t3x0 := headPair H 3 0
def t0x4 := headPair H 0 4
def t1x3 := headPair H 1 3
def t2x2 := headPair H 2 2
def t3x1 := headPair H 3 1
def t4x0 := headPair H 4 0
def t0x5 := headPair H 0 5
def t1x4 := headPair H 1 4
def t2x3 := headPair H 2 3
def t3x2 := headPair H 3 2
def t4x1 := headPair H 4 1
def t5x0 := headPair H 5 0
def t0x6 := headPair H 0 6
def t1x5 := headPair H 1 5
def t2x4 := headPair H 2 4
def t3x3 := headPair H 3 3
def t4x2 := headPair H 4 2
def t5x1 := headPair H 5 1
def t6x0 := headPair H 6 0
def t0x7 := headPair H 0 7
def t1x6 := headPair H 1 6
def t2x5 := headPair H 2 5
def t3x4 := headPair H 3 4
def t4x3 := headPair H 4 3
def t5x2 := headPair H 5 2
def t6x1 := headPair H 6 1
def t7x0 := headPair H 7 0
def t0x8 := headPair H 0 8
def t1x7 := headPair H 1 7
def t2x6 := headPair H 2 6
def t3x5 := headPair H 3 5
def t4x4 := headPair H 4 4
def t5x3 := headPair H 5 3
def t6x2 := headPair H 6 2
def t7x1 := headPair H 7 1
def t8x0 := headPair H 8 0
def t0x9 := headPair H 0 9
def t1x8 := headPair H 1 8
def t2x7 := headPair H 2 7
def t3x6 := headPair H 3 6
def t4x5 := headPair H 4 5
def t5x4 := headPair H 5 4
def t6x3 := headPair H 6 3
def t7x2 := headPair H 7 2
def t8x1 := headPair H 8 1
def t9x0 := headPair H 9 0
def bank : HeadBank H := fun k i e =>
  match k,e with
  | 0,0 => some (t0x0 i)
  | 0,1 => some (t0x1 i)
  | 1,0 => some (t1x0 i)
  | 0,2 => some (t0x2 i)
  | 1,1 => some (t1x1 i)
  | 2,0 => some (t2x0 i)
  | 0,3 => some (t0x3 i)
  | 1,2 => some (t1x2 i)
  | 2,1 => some (t2x1 i)
  | 3,0 => some (t3x0 i)
  | 0,4 => some (t0x4 i)
  | 1,3 => some (t1x3 i)
  | 2,2 => some (t2x2 i)
  | 3,1 => some (t3x1 i)
  | 4,0 => some (t4x0 i)
  | 0,5 => some (t0x5 i)
  | 1,4 => some (t1x4 i)
  | 2,3 => some (t2x3 i)
  | 3,2 => some (t3x2 i)
  | 4,1 => some (t4x1 i)
  | 5,0 => some (t5x0 i)
  | 0,6 => some (t0x6 i)
  | 1,5 => some (t1x5 i)
  | 2,4 => some (t2x4 i)
  | 3,3 => some (t3x3 i)
  | 4,2 => some (t4x2 i)
  | 5,1 => some (t5x1 i)
  | 6,0 => some (t6x0 i)
  | 0,7 => some (t0x7 i)
  | 1,6 => some (t1x6 i)
  | 2,5 => some (t2x5 i)
  | 3,4 => some (t3x4 i)
  | 4,3 => some (t4x3 i)
  | 5,2 => some (t5x2 i)
  | 6,1 => some (t6x1 i)
  | 7,0 => some (t7x0 i)
  | 0,8 => some (t0x8 i)
  | 1,7 => some (t1x7 i)
  | 2,6 => some (t2x6 i)
  | 3,5 => some (t3x5 i)
  | 4,4 => some (t4x4 i)
  | 5,3 => some (t5x3 i)
  | 6,2 => some (t6x2 i)
  | 7,1 => some (t7x1 i)
  | 8,0 => some (t8x0 i)
  | 0,9 => some (t0x9 i)
  | 1,8 => some (t1x8 i)
  | 2,7 => some (t2x7 i)
  | 3,6 => some (t3x6 i)
  | 4,5 => some (t4x5 i)
  | 5,4 => some (t5x4 i)
  | 6,3 => some (t6x3 i)
  | 7,2 => some (t7x2 i)
  | 8,1 => some (t8x1 i)
  | 9,0 => some (t9x0 i)
  | _,_ => none
def table := rollBank bank
theorem tableOK : table=headAt X := rollBankEq bank
#print axioms tableOK
end Top9R0
namespace Top9R1
def X := cache 1 Rates9c1.rows
def H := headAt X
theorem ok : X=Ending.sliced 1 := cacheEq 1 Rates9c1.rows
def t0x0 := headPair H 0 0
def t0x1 := headPair H 0 1
def t1x0 := headPair H 1 0
def t0x2 := headPair H 0 2
def t1x1 := headPair H 1 1
def t2x0 := headPair H 2 0
def t0x3 := headPair H 0 3
def t1x2 := headPair H 1 2
def t2x1 := headPair H 2 1
def t3x0 := headPair H 3 0
def t0x4 := headPair H 0 4
def t1x3 := headPair H 1 3
def t2x2 := headPair H 2 2
def t3x1 := headPair H 3 1
def t4x0 := headPair H 4 0
def t0x5 := headPair H 0 5
def t1x4 := headPair H 1 4
def t2x3 := headPair H 2 3
def t3x2 := headPair H 3 2
def t4x1 := headPair H 4 1
def t5x0 := headPair H 5 0
def t0x6 := headPair H 0 6
def t1x5 := headPair H 1 5
def t2x4 := headPair H 2 4
def t3x3 := headPair H 3 3
def t4x2 := headPair H 4 2
def t5x1 := headPair H 5 1
def t6x0 := headPair H 6 0
def t0x7 := headPair H 0 7
def t1x6 := headPair H 1 6
def t2x5 := headPair H 2 5
def t3x4 := headPair H 3 4
def t4x3 := headPair H 4 3
def t5x2 := headPair H 5 2
def t6x1 := headPair H 6 1
def t7x0 := headPair H 7 0
def t0x8 := headPair H 0 8
def t1x7 := headPair H 1 7
def t2x6 := headPair H 2 6
def t3x5 := headPair H 3 5
def t4x4 := headPair H 4 4
def t5x3 := headPair H 5 3
def t6x2 := headPair H 6 2
def t7x1 := headPair H 7 1
def t8x0 := headPair H 8 0
def t0x9 := headPair H 0 9
def t1x8 := headPair H 1 8
def t2x7 := headPair H 2 7
def t3x6 := headPair H 3 6
def t4x5 := headPair H 4 5
def t5x4 := headPair H 5 4
def t6x3 := headPair H 6 3
def t7x2 := headPair H 7 2
def t8x1 := headPair H 8 1
def t9x0 := headPair H 9 0
def bank : HeadBank H := fun k i e =>
  match k,e with
  | 0,0 => some (t0x0 i)
  | 0,1 => some (t0x1 i)
  | 1,0 => some (t1x0 i)
  | 0,2 => some (t0x2 i)
  | 1,1 => some (t1x1 i)
  | 2,0 => some (t2x0 i)
  | 0,3 => some (t0x3 i)
  | 1,2 => some (t1x2 i)
  | 2,1 => some (t2x1 i)
  | 3,0 => some (t3x0 i)
  | 0,4 => some (t0x4 i)
  | 1,3 => some (t1x3 i)
  | 2,2 => some (t2x2 i)
  | 3,1 => some (t3x1 i)
  | 4,0 => some (t4x0 i)
  | 0,5 => some (t0x5 i)
  | 1,4 => some (t1x4 i)
  | 2,3 => some (t2x3 i)
  | 3,2 => some (t3x2 i)
  | 4,1 => some (t4x1 i)
  | 5,0 => some (t5x0 i)
  | 0,6 => some (t0x6 i)
  | 1,5 => some (t1x5 i)
  | 2,4 => some (t2x4 i)
  | 3,3 => some (t3x3 i)
  | 4,2 => some (t4x2 i)
  | 5,1 => some (t5x1 i)
  | 6,0 => some (t6x0 i)
  | 0,7 => some (t0x7 i)
  | 1,6 => some (t1x6 i)
  | 2,5 => some (t2x5 i)
  | 3,4 => some (t3x4 i)
  | 4,3 => some (t4x3 i)
  | 5,2 => some (t5x2 i)
  | 6,1 => some (t6x1 i)
  | 7,0 => some (t7x0 i)
  | 0,8 => some (t0x8 i)
  | 1,7 => some (t1x7 i)
  | 2,6 => some (t2x6 i)
  | 3,5 => some (t3x5 i)
  | 4,4 => some (t4x4 i)
  | 5,3 => some (t5x3 i)
  | 6,2 => some (t6x2 i)
  | 7,1 => some (t7x1 i)
  | 8,0 => some (t8x0 i)
  | 0,9 => some (t0x9 i)
  | 1,8 => some (t1x8 i)
  | 2,7 => some (t2x7 i)
  | 3,6 => some (t3x6 i)
  | 4,5 => some (t4x5 i)
  | 5,4 => some (t5x4 i)
  | 6,3 => some (t6x3 i)
  | 7,2 => some (t7x2 i)
  | 8,1 => some (t8x1 i)
  | 9,0 => some (t9x0 i)
  | _,_ => none
def table := rollBank bank
theorem tableOK : table=headAt X := rollBankEq bank
#print axioms tableOK
end Top9R1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
