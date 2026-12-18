import Uniform2754ChainPrefixProofUnify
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



def bump (b n k : ℕ) (H : ℕ → ℕ → ℕ) (a t : ℕ) :=
  (16*radix b)^(n-(k+a+t))*H a t

theorem raise (b n k s a t : ℕ) (H : ℕ → ℕ → ℕ) (h : k+a+t ≤ n) :
    (H a t:ℚ)/denominator b (k+a+t)/s = (bump b n k H a t:ℚ)/(denominator b n*s:ℕ) := by
  have hz : denominator b n = (16*radix b)^(n-(k+a+t))*denominator b (k+a+t) := by
    unfold denominator
    rw [mul_left_comm,←pow_add,show n-(k+a+t)+(k+a+t+1)=n+1 by omega]
  have x := (limits b).1
  rw [hz,Nat.cast_mul,Nat.cast_mul,←div_mul_eq_div_div,bump,Nat.cast_mul,mul_assoc]
  rw [mul_div_mul_left _ _ (by positivity)]

def branch (u b n k : ℕ) (L : List Pair) (H : ℕ → ℕ → ℕ) :=
  amount n (den u b) (base L) (packed L n) (bump b n k H)
def scale (u b n s : ℕ) := (den u b)^n * (denominator b n*s)

theorem branchEq (u b n k s : ℕ) (L : List Pair) (H : ℕ → ℕ → ℕ)
    (F : ℕ → ℕ → ℚ) (hd : 0 < den u b) (l : k+L.length ≤ n)
    (e : ∀ a t, k+a+t ≤ n → F a t = (H a t:ℚ)/denominator b (k+a+t)/s) :
    schedule (L.map (fraction (den u b))) F 0 0 =
      (branch u b n k L H:ℚ) / scale u b n s := by
  have z := scheduleNat L n (den u b) (denominator b n*s) hd (by omega) F (bump b n k H)
    (fun a t h => (e a t (by omega)).trans (raise b n k s a t H (by omega)))
  simp only [z,branch,scale,Nat.cast_mul,Nat.cast_pow,div_mul_eq_div_div]

#print axioms branchEq
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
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




def low (u b n : ℕ) (w : Window) (i j : Bool) (T : Table) (cut : ℕ) :=
  branch u b n w.k (detail u b n w)
    (fun a t => if a+t<cut then fineSum u b n w i j T a t else 0)

def high (u b n k r : ℕ) (i j : Bool) (T : Pool) (cut : ℕ) :=
  branch u b n k (pool u b n k r)
    (fun a t => if a+t<cut then 0 else poolSum u b n k r i j T a t)

theorem lowEq (u b n s : ℕ) (w : Window) (i j : Bool) (T : Table) (cut : ℕ)
    (hd : 0 < den u b) (hw : w.k+w.x+w.y+w.z ≤ n) :
    schedule (Fine.grid n u b w) (stopAt cut (localPrice u b n w i j (decode s T))) 0 0 =
    (low u b n w i j T cut:ℚ) / scale u b n s := by
  have len := fineSize u b n w hw
  rw [←detailEq u b n w hd,List.length_map] at len
  rw [←detailEq u b n w hd,low]
  refine branchEq _ _ _ _ _ _ _ _ hd (by omega) ?_
  intro a t h
  unfold stopAt
  by_cases e : a+t<cut
  · rw [if_pos e,if_pos e]; exact fineEq u b n w i j T s a t h
  simp [e]

theorem highEq (u b n k r s : ℕ) (i j : Bool) (T : Pool) (cut : ℕ)
    (hd : 0 < den u b) (hw : k+r ≤ n) :
    schedule (Coarse.grid n u b k r) (Coarse.fromCut cut
      (Coarse.price u b n k r i j (unpackPool s T))) 0 0 =
    (high u b n k r i j T cut:ℚ) / scale u b n s := by
  have len := coarseSize u b k r n hw
  rw [←poolEq u b n k r hd,List.length_map] at len
  rw [←poolEq u b n k r hd,high]
  refine branchEq _ _ _ _ _ _ _ _ hd (by omega) ?_
  intro a t h
  unfold Coarse.fromCut
  by_cases e : a+t<cut
  · simp [e]
  rw [if_neg e,if_neg e]; exact Mixed.poolEq u b n k r i j T s a t h

#print axioms lowEq
#print axioms highEq
end Packed
end Mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
