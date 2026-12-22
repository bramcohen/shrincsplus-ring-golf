import Uniform2754ChainOrderedProofNativeHeadBank
import Uniform2754ChainOrderedProofNativeHeadBank7
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
namespace Rates8c0
def a0x0 := headRateRow 0 0 8 false
def a0x1 := headRateRow 0 0 8 true
def a1x0 := headRateRow 0 1 7 false
def a1x1 := headRateRow 0 1 7 true
def a2x0 := headRateRow 0 2 6 false
def a2x1 := headRateRow 0 2 6 true
def a3x0 := headRateRow 0 3 5 false
def a3x1 := headRateRow 0 3 5 true
def a4x0 := headRateRow 0 4 4 false
def a4x1 := headRateRow 0 4 4 true
def a5x0 := headRateRow 0 5 3 false
def a5x1 := headRateRow 0 5 3 true
def a6x0 := headRateRow 0 6 2 false
def a6x1 := headRateRow 0 6 2 true
def a7x0 := headRateRow 0 7 1 false
def a7x1 := headRateRow 0 7 1 true
def a8x0 := headRateRow 0 8 0 false
def a8x1 := headRateRow 0 8 0 true
def layer (k : ℕ) (i : Bool) : Option (Row 0) :=
  match k,i with
  | 0,false => some a0x0
  | 0,true => some a0x1
  | 1,false => some a1x0
  | 1,true => some a1x1
  | 2,false => some a2x0
  | 2,true => some a2x1
  | 3,false => some a3x0
  | 3,true => some a3x1
  | 4,false => some a4x0
  | 4,true => some a4x1
  | 5,false => some a5x0
  | 5,true => some a5x1
  | 6,false => some a6x0
  | 6,true => some a6x1
  | 7,false => some a7x0
  | 7,true => some a7x1
  | 8,false => some a8x0
  | 8,true => some a8x1
  | _,_ => none
def rows : Rows 0 := fun k i e l =>
  if k+e=8 ∧ l=0 then layer k i else Rates7c0.rows k i e l
#print axioms rows
end Rates8c0
namespace Rates8c1
def a0x0 := headRateRow 1 0 8 false
def a0x1 := headRateRow 1 0 8 true
def a1x0 := headRateRow 1 1 7 false
def a1x1 := headRateRow 1 1 7 true
def a2x0 := headRateRow 1 2 6 false
def a2x1 := headRateRow 1 2 6 true
def a3x0 := headRateRow 1 3 5 false
def a3x1 := headRateRow 1 3 5 true
def a4x0 := headRateRow 1 4 4 false
def a4x1 := headRateRow 1 4 4 true
def a5x0 := headRateRow 1 5 3 false
def a5x1 := headRateRow 1 5 3 true
def a6x0 := headRateRow 1 6 2 false
def a6x1 := headRateRow 1 6 2 true
def a7x0 := headRateRow 1 7 1 false
def a7x1 := headRateRow 1 7 1 true
def a8x0 := headRateRow 1 8 0 false
def a8x1 := headRateRow 1 8 0 true
def layer (k : ℕ) (i : Bool) : Option (Row 1) :=
  match k,i with
  | 0,false => some a0x0
  | 0,true => some a0x1
  | 1,false => some a1x0
  | 1,true => some a1x1
  | 2,false => some a2x0
  | 2,true => some a2x1
  | 3,false => some a3x0
  | 3,true => some a3x1
  | 4,false => some a4x0
  | 4,true => some a4x1
  | 5,false => some a5x0
  | 5,true => some a5x1
  | 6,false => some a6x0
  | 6,true => some a6x1
  | 7,false => some a7x0
  | 7,true => some a7x1
  | 8,false => some a8x0
  | 8,true => some a8x1
  | _,_ => none
def rows : Rows 1 := fun k i e l =>
  if k+e=8 ∧ l=0 then layer k i else Rates7c1.rows k i e l
#print axioms rows
end Rates8c1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
