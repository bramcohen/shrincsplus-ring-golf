import Uniform2754ChainPrefixProofRealize
import Uniform2754ChainPrefixProofNatGrid
import Uniform2754ChainPrefixProofJoint
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}



namespace Mixed


namespace Packed
open _root_.Alias29.Radix






structure Page where
  detailed : Table
  pooled : Pool

def upward (x d : ℕ) := (x+(d-1))/d

theorem covered (x d : ℕ) (hd : 0 < d) : x ≤ d * upward x d := by
  have r := Nat.mod_add_div (x+(d-1)) d
  have t := Nat.mod_lt (x+(d-1)) hd
  unfold upward
  omega

variable (u n : ℕ) (b : Fin 11) (C : Coarse.Cuts) (finalPage : Page)

def step (a : ℕ) (next : Page) : Page where
  detailed := fun i j w =>
    let cut := C a i j w
    upward (low u a n w i j next.detailed cut +
      high u a n w.k (w.x+w.y+w.z) i j next.pooled cut) (scale u a n 1)
  pooled := fun i j k r => upward (high u a n k r i j next.pooled 0) (scale u a n 1)

def rewind : ℕ → Page
  | 0 => finalPage
  | t+1 => step u n C (b.val-(t+1)) (rewind t)

def atBlock (a : ℕ) := rewind u n b C finalPage (b.val-a)

theorem lastBlock : atBlock u n b C finalPage b.val = finalPage := by
  rw [atBlock,Nat.sub_self,rewind]

theorem before (a : ℕ) (ha : a < b.val) :
    atBlock u n b C finalPage a =
      step u n C a (atBlock u n b C finalPage (a+1)) := by
  unfold atBlock
  rw [show b.val-a=b.val-(a+1)+1 by omega,rewind,show b.val-(b.val-(a+1)+1)=a by omega]

theorem checked (hu : Width u) (s : ℕ) (hs : 0<s) :
    checks u n s b (fun a => (atBlock u n b C finalPage a).detailed)
      (fun a => (atBlock u n b C finalPage a).pooled) C := by
  have pos (a : ℕ) : 0 < scale u a n 1 := by
    have hd := denPos hu a
    have h := (limits a).1
    unfold scale denominator
    positivity
  refine ⟨?_,?_,hs⟩
  · intro a ha i j w _
    dsimp only
    rw [before u n b C finalPage a ha]
    exact covered _ _ (pos a)
  intro a ha i j k r _
  dsimp only
  rw [before u n b C finalPage a ha]
  exact covered _ _ (pos a)

#print axioms checked
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
