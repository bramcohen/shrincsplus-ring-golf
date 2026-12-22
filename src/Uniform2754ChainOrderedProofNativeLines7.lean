import Uniform2754ChainOrderedProofNativePackedBook
import Uniform2754ChainOrderedProofNativeBankD7
import Uniform2754ChainOrderedProofNativeLines6
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Lines7
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
open Contract
def X := cache 2 ThirdBank7.rows
def G := Contract.sheet X
theorem ok : X=Ending.sliced 2 := cacheEq 2 ThirdBank7.rows
def prolong {H Y : Grid} (B : Stored H) (h : H=Y) : Stored Y where
  get k i d o j := ⟨(B.get k i d o j).value, by rw [(B.get k i d o j).checked,h]⟩
def prior : Stored G := prolong Lines6.bank (congrArg Contract.sheet (Lines6.ok.trans ok.symm))
def save0x7 : ∀ i o j, Line G 0 7 i o j
  | false,false,false => cacheLine G 0 7 false false false
  | false,false,true => cacheLine G 0 7 false false true
  | false,true,false => cacheLine G 0 7 false true false
  | false,true,true => cacheLine G 0 7 false true true
  | true,false,false => cacheLine G 0 7 true false false
  | true,false,true => cacheLine G 0 7 true false true
  | true,true,false => cacheLine G 0 7 true true false
  | true,true,true => cacheLine G 0 7 true true true
def save1x6 : ∀ i o j, Line G 1 6 i o j
  | false,false,false => cacheLine G 1 6 false false false
  | false,false,true => cacheLine G 1 6 false false true
  | false,true,false => cacheLine G 1 6 false true false
  | false,true,true => cacheLine G 1 6 false true true
  | true,false,false => cacheLine G 1 6 true false false
  | true,false,true => cacheLine G 1 6 true false true
  | true,true,false => cacheLine G 1 6 true true false
  | true,true,true => cacheLine G 1 6 true true true
def save2x5 : ∀ i o j, Line G 2 5 i o j
  | false,false,false => cacheLine G 2 5 false false false
  | false,false,true => cacheLine G 2 5 false false true
  | false,true,false => cacheLine G 2 5 false true false
  | false,true,true => cacheLine G 2 5 false true true
  | true,false,false => cacheLine G 2 5 true false false
  | true,false,true => cacheLine G 2 5 true false true
  | true,true,false => cacheLine G 2 5 true true false
  | true,true,true => cacheLine G 2 5 true true true
def save3x4 : ∀ i o j, Line G 3 4 i o j
  | false,false,false => cacheLine G 3 4 false false false
  | false,false,true => cacheLine G 3 4 false false true
  | false,true,false => cacheLine G 3 4 false true false
  | false,true,true => cacheLine G 3 4 false true true
  | true,false,false => cacheLine G 3 4 true false false
  | true,false,true => cacheLine G 3 4 true false true
  | true,true,false => cacheLine G 3 4 true true false
  | true,true,true => cacheLine G 3 4 true true true
def save4x3 : ∀ i o j, Line G 4 3 i o j
  | false,false,false => cacheLine G 4 3 false false false
  | false,false,true => cacheLine G 4 3 false false true
  | false,true,false => cacheLine G 4 3 false true false
  | false,true,true => cacheLine G 4 3 false true true
  | true,false,false => cacheLine G 4 3 true false false
  | true,false,true => cacheLine G 4 3 true false true
  | true,true,false => cacheLine G 4 3 true true false
  | true,true,true => cacheLine G 4 3 true true true
def save5x2 : ∀ i o j, Line G 5 2 i o j
  | false,false,false => cacheLine G 5 2 false false false
  | false,false,true => cacheLine G 5 2 false false true
  | false,true,false => cacheLine G 5 2 false true false
  | false,true,true => cacheLine G 5 2 false true true
  | true,false,false => cacheLine G 5 2 true false false
  | true,false,true => cacheLine G 5 2 true false true
  | true,true,false => cacheLine G 5 2 true true false
  | true,true,true => cacheLine G 5 2 true true true
def save6x1 : ∀ i o j, Line G 6 1 i o j
  | false,false,false => cacheLine G 6 1 false false false
  | false,false,true => cacheLine G 6 1 false false true
  | false,true,false => cacheLine G 6 1 false true false
  | false,true,true => cacheLine G 6 1 false true true
  | true,false,false => cacheLine G 6 1 true false false
  | true,false,true => cacheLine G 6 1 true false true
  | true,true,false => cacheLine G 6 1 true true false
  | true,true,true => cacheLine G 6 1 true true true
def save7x0 : ∀ i o j, Line G 7 0 i o j
  | false,false,false => cacheLine G 7 0 false false false
  | false,false,true => cacheLine G 7 0 false false true
  | false,true,false => cacheLine G 7 0 false true false
  | false,true,true => cacheLine G 7 0 false true true
  | true,false,false => cacheLine G 7 0 true false false
  | true,false,true => cacheLine G 7 0 true false true
  | true,true,false => cacheLine G 7 0 true true false
  | true,true,true => cacheLine G 7 0 true true true
def bank : Stored G where
 get k i d o j := match k,d with
  | 0, 7 => save0x7 i o j
  | 1, 6 => save1x6 i o j
  | 2, 5 => save2x5 i o j
  | 3, 4 => save3x4 i o j
  | 4, 3 => save4x3 i o j
  | 5, 2 => save5x2 i o j
  | 6, 1 => save6x1 i o j
  | 7, 0 => save7x0 i o j
  | k,d => prior.get k i d o j
def table := stored bank
theorem tableOK : table=Contract.sheet X := storedEq bank
#print axioms tableOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Lines7
