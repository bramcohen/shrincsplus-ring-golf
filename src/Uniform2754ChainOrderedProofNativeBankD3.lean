import Uniform2754ChainOrderedProofNativeFrozen
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank0
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def a0x0 := sharedGroup 28 0 0 0
def a0x1 := sharedGroup 28 0 0 1
def layer (e : ℕ) (i : Bool) : Option (Triple.Bundle 28) :=
  match e,i with
  | 0,false => some a0x0
  | 0,true => some a0x1
  | _,_ => none
def deck (e l : ℕ) (i : Bool) := if e+l=0 then layer e i else none
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank0
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank1
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def a0x0 := sharedGroup 28 0 1 0
def a0x1 := sharedGroup 28 0 1 1
def a1x0 := sharedGroup 28 1 0 0
def a1x1 := sharedGroup 28 1 0 1
def layer (e : ℕ) (i : Bool) : Option (Triple.Bundle 28) :=
  match e,i with
  | 0,false => some a0x0
  | 0,true => some a0x1
  | 1,false => some a1x0
  | 1,true => some a1x1
  | _,_ => none
def deck (e l : ℕ) (i : Bool) := if e+l=1 then layer e i else ThirdBank0.deck e l i
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank1
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank2
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def a0x0 := sharedGroup 28 0 2 0
def a0x1 := sharedGroup 28 0 2 1
def a1x0 := sharedGroup 28 1 1 0
def a1x1 := sharedGroup 28 1 1 1
def a2x0 := sharedGroup 28 2 0 0
def a2x1 := sharedGroup 28 2 0 1
def layer (e : ℕ) (i : Bool) : Option (Triple.Bundle 28) :=
  match e,i with
  | 0,false => some a0x0
  | 0,true => some a0x1
  | 1,false => some a1x0
  | 1,true => some a1x1
  | 2,false => some a2x0
  | 2,true => some a2x1
  | _,_ => none
def deck (e l : ℕ) (i : Bool) := if e+l=2 then layer e i else ThirdBank1.deck e l i
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank2
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank3
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
def a0x0 := sharedGroup 28 0 3 0
def a0x1 := sharedGroup 28 0 3 1
def a1x0 := sharedGroup 28 1 2 0
def a1x1 := sharedGroup 28 1 2 1
def a2x0 := sharedGroup 28 2 1 0
def a2x1 := sharedGroup 28 2 1 1
def a3x0 := sharedGroup 28 3 0 0
def a3x1 := sharedGroup 28 3 0 1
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
  | _,_ => none
def deck (e l : ℕ) (i : Bool) := if e+l=3 then layer e i else ThirdBank2.deck e l i
def rows : Rows 2 := Triple.rows deck
#print axioms rows
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.ThirdBank3
