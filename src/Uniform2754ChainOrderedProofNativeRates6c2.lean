import Uniform2754ChainOrderedProofNativeRates6c2Part0
import Uniform2754ChainOrderedProofNativeRates6c2Part1
import Uniform2754ChainOrderedProofNativeRates6c2Part2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates6c2
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def deck (e l : ℕ) (i : Bool) : Option (Triple.Bundle 6) :=
  match e,l,i with
  | 3,3,false => some r3x3x0
  | 3,3,true => some r3x3x1
  | 2,4,false => some r2x4x0
  | 2,4,true => some r2x4x1
  | 4,2,false => some r4x2x0
  | 4,2,true => some r4x2x1
  | 2,3,false => some r2x3x0
  | 2,3,true => some r2x3x1
  | 3,2,false => some r3x2x0
  | 3,2,true => some r3x2x1
  | 2,2,false => some r2x2x0
  | 2,2,true => some r2x2x1
  | 1,5,false => some r1x5x0
  | 1,5,true => some r1x5x1
  | 5,1,false => some r5x1x0
  | 5,1,true => some r5x1x1
  | 1,4,false => some r1x4x0
  | 1,4,true => some r1x4x1
  | 4,1,false => some r4x1x0
  | 4,1,true => some r4x1x1
  | 1,3,false => some r1x3x0
  | 1,3,true => some r1x3x1
  | 3,1,false => some r3x1x0
  | 3,1,true => some r3x1x1
  | 1,2,false => some r1x2x0
  | 1,2,true => some r1x2x1
  | 2,1,false => some r2x1x0
  | 2,1,true => some r2x1x1
  | 1,1,false => some r1x1x0
  | 1,1,true => some r1x1x1
  | 0,6,false => some r0x6x0
  | 0,6,true => some r0x6x1
  | 6,0,false => some r6x0x0
  | 6,0,true => some r6x0x1
  | 0,5,false => some r0x5x0
  | 0,5,true => some r0x5x1
  | 5,0,false => some r5x0x0
  | 5,0,true => some r5x0x1
  | 0,4,false => some r0x4x0
  | 0,4,true => some r0x4x1
  | 4,0,false => some r4x0x0
  | 4,0,true => some r4x0x1
  | 0,3,false => some r0x3x0
  | 0,3,true => some r0x3x1
  | 3,0,false => some r3x0x0
  | 3,0,true => some r3x0x1
  | 0,2,false => some r0x2x0
  | 0,2,true => some r0x2x1
  | 2,0,false => some r2x0x0
  | 2,0,true => some r2x0x1
  | 0,1,false => some r0x1x0
  | 0,1,true => some r0x1x1
  | 1,0,false => some r1x0x0
  | 1,0,true => some r1x0x1
  | 0,0,false => some r0x0x0
  | 0,0,true => some r0x0x1
  | _,_,_ => none
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Rates6c2
