import Uniform2754ChainOrderedProofNativePackedBook
import Uniform2754ChainOrderedProofNativeBankD8
import Uniform2754ChainOrderedProofNativeLines7
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Lines8
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open scoped Classical
noncomputable section
set_option exponentiation.threshold 20000000
set_option maxRecDepth 40000
set_option maxHeartbeats 300000000
set_option Elab.async false
open Contract
def X := cache 2 ThirdBank8.rows
def G := Contract.sheet X
theorem ok : X=Ending.sliced 2 := cacheEq 2 ThirdBank8.rows
def prolong {H Y : Grid} (B : Stored H) (h : H=Y) : Stored Y where
  get k i d o j := ⟨(B.get k i d o j).value, by rw [(B.get k i d o j).checked,h]⟩
def prior : Stored G := prolong Lines7.bank (congrArg Contract.sheet (Lines7.ok.trans ok.symm))
macro "memoRate " g:ident k:num d:num : term =>
  `(show ∀ i o j, Line $g $k $d i o j from fun i o j => match i,o,j with
    | false,false,false => cacheLine $g $k $d false false false
    | false,false,true => cacheLine $g $k $d false false true
    | false,true,false => cacheLine $g $k $d false true false
    | false,true,true => cacheLine $g $k $d false true true
    | true,false,false => cacheLine $g $k $d true false false
    | true,false,true => cacheLine $g $k $d true false true
    | true,true,false => cacheLine $g $k $d true true false
    | true,true,true => cacheLine $g $k $d true true true
    )
def save0x8 := memoRate G 0 8
def save1x7 := memoRate G 1 7
def save2x6 := memoRate G 2 6
def save3x5 := memoRate G 3 5
def save4x4 := memoRate G 4 4
def save5x3 := memoRate G 5 3
def save6x2 := memoRate G 6 2
def save7x1 := memoRate G 7 1
def save8x0 := memoRate G 8 0
def bank : Stored G where
 get k i d o j := match k,d with
  | 0, 8 => save0x8 i o j
  | 1, 7 => save1x7 i o j
  | 2, 6 => save2x6 i o j
  | 3, 5 => save3x5 i o j
  | 4, 4 => save4x4 i o j
  | 5, 3 => save5x3 i o j
  | 6, 2 => save6x2 i o j
  | 7, 1 => save7x1 i o j
  | 8, 0 => save8x0 i o j
  | k,d => prior.get k i d o j
def table := stored bank
theorem tableOK : table=Contract.sheet X := storedEq bank
#print axioms tableOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Lines8
