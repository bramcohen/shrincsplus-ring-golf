import Uniform2754ChainOrderedProofNativeStripe0
import Uniform2754ChainOrderedProofNativeStripe1
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat
open _root_.Alias29 _root_.Alias29.CDF RapidRank
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1000000
set_option Elab.async false
def loaded (i a j n : Bool) : Store i a j n :=
  match i,a,j,n with
  | false,false,false,false => a0
  | false,false,false,true => a1
  | false,false,true,false => a2
  | false,false,true,true => a3
  | false,true,false,false => a4
  | false,true,false,true => a5
  | false,true,true,false => a6
  | false,true,true,true => a7
  | true,false,false,false => a8
  | true,false,false,true => a9
  | true,false,true,false => a10
  | true,false,true,true => a11
  | true,true,false,false => a12
  | true,true,false,true => a13
  | true,true,true,false => a14
  | true,true,true,true => a15
def frozen : Bank := fun i a j n => (loaded i a j n).rows
theorem frozenEq : frozen=atoms := by
  funext i a j n
  exact (loaded i a j n).saved
theorem fastEntry (L : ℕ) (neg : Bool) (e l : ℕ) (i flag : Bool) {v : ℕ × ℕ}
    (h : v=cell frozen L neg e l i flag) :
    v=record 8 L neg e l i flag :=
  h.trans (cellEq frozenEq L neg e l i flag)
#print axioms fastEntry
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Third.Flat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Triple
open _root_.Alias29 _root_.Alias29.CDF RapidRank
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1000000
set_option Elab.async false
open Ending.Third.Flat
macro "sharedGroup " n:num e:num l:num i:num : term =>
  `(save $n $e $l (decide ($i = 1)) (storedRate $n $e $l $i 0 0) (storedRate $n $e $l $i 0 1)
    (storedRate $n $e $l $i 1 0) (storedRate $n $e $l $i 1 1)
    (fastEntry _ _ _ _ _ _ (by decide +kernel)) (fastEntry _ _ _ _ _ _ (by decide +kernel))
    (fastEntry _ _ _ _ _ _ (by decide +kernel)) (fastEntry _ _ _ _ _ _ (by decide +kernel)))
def sample6 := sharedGroup 6 3 2 0
#print axioms sample6
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Triple
