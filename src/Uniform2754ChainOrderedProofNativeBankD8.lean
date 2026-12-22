import Uniform2754ChainOrderedProofNativeFrozen
import Uniform2754ChainOrderedProofNativeBankD7
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank8
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def a0x0 := sharedGroup 28 0 8 0
def a0x1 := sharedGroup 28 0 8 1
def a1x0 := sharedGroup 28 1 7 0
def a1x1 := sharedGroup 28 1 7 1
def a2x0 := sharedGroup 28 2 6 0
def a2x1 := sharedGroup 28 2 6 1
def a3x0 := sharedGroup 28 3 5 0
def a3x1 := sharedGroup 28 3 5 1
def a4x0 := sharedGroup 28 4 4 0
def a4x1 := sharedGroup 28 4 4 1
def a5x0 := sharedGroup 28 5 3 0
def a5x1 := sharedGroup 28 5 3 1
def a6x0 := sharedGroup 28 6 2 0
def a6x1 := sharedGroup 28 6 2 1
def a7x0 := sharedGroup 28 7 1 0
def a7x1 := sharedGroup 28 7 1 1
def a8x0 := sharedGroup 28 8 0 0
def a8x1 := sharedGroup 28 8 0 1
def layer (e : ℕ) (i : Bool) : Option (Triple.Bundle 28) :=
  match e,i with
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
def deck (e l : ℕ) (i : Bool) := if e+l=8 then layer e i else ThirdBank7.deck e l i
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank8
