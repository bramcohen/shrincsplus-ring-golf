import Uniform2754ChainOrderedProofNativeFrozen
import Uniform2754ChainOrderedProofNativeBankD3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank4
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def a0x0 := sharedGroup 28 0 4 0
def a0x1 := sharedGroup 28 0 4 1
def a1x0 := sharedGroup 28 1 3 0
def a1x1 := sharedGroup 28 1 3 1
def a2x0 := sharedGroup 28 2 2 0
def a2x1 := sharedGroup 28 2 2 1
def a3x0 := sharedGroup 28 3 1 0
def a3x1 := sharedGroup 28 3 1 1
def a4x0 := sharedGroup 28 4 0 0
def a4x1 := sharedGroup 28 4 0 1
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
  | _,_ => none
def deck (e l : ℕ) (i : Bool) := if e+l=4 then layer e i else ThirdBank3.deck e l i
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank4
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank5
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def a0x0 := sharedGroup 28 0 5 0
def a0x1 := sharedGroup 28 0 5 1
def a1x0 := sharedGroup 28 1 4 0
def a1x1 := sharedGroup 28 1 4 1
def a2x0 := sharedGroup 28 2 3 0
def a2x1 := sharedGroup 28 2 3 1
def a3x0 := sharedGroup 28 3 2 0
def a3x1 := sharedGroup 28 3 2 1
def a4x0 := sharedGroup 28 4 1 0
def a4x1 := sharedGroup 28 4 1 1
def a5x0 := sharedGroup 28 5 0 0
def a5x1 := sharedGroup 28 5 0 1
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
  | _,_ => none
def deck (e l : ℕ) (i : Bool) := if e+l=5 then layer e i else ThirdBank4.deck e l i
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank5
