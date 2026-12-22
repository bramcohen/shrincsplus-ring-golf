import Uniform2754ChainLateProofDpDirectRows
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
open Contacts Paths _root_.Alias29.Radix
set_option maxRecDepth 12000
noncomputable section
set_option maxHeartbeats 1500000

def keptAt (Q : Schedule) : _root_.Uniform2754.DirectKernel.Kept :=
  fun o a x y z tx ty tz => Q o ⟨a,x,y,z,tx,ty,tz⟩

variable (B : Bank) (v s u b n : ℕ) (p : _root_.Uniform2754.DirectKernel.Page)

def detailCost (w : Window) (i : Bool) (cut : ℕ) :=
  segment B v s u b n w.k i (Packed.detail u b n w)
    (fun d => p.detail n (w.k+d) w.x w.y w.tx w.ty) 0 cut

def poolCost (k r : ℕ) (i : Bool) (cut : ℕ) :=
  segment B v s u b n k i (Packed.pool u b n k r)
    (fun d => p.other n (k+d) r) (min (n+1) cut) (n+1)

variable {A : Deck} {N : ℕ} {Q : Schedule} {P : Reserve}
  (a : Certified B v s n N A) (h : _root_.Uniform2754.DirectKernel.Matches v n p (keptAt Q) P) (bits : ℕ)
include a h

theorem detailOK (w : Window) (i : Bool) (cut : ℕ) (hx : w.x ≤ n) (ht : w.tx ≤ 2) (hu : w.ty ≤ 2) :
    Sound (detailCost B v s u b n p w i cut) (Larger.keepRows u b n bits N A w i Q cut) := by
  have eq := segmentOK B v s u b n w.k i (Packed.detail u b n w)
    (fun d => p.detail n (w.k+d) w.x w.y w.tx w.ty) bits
    (fun d o t r => Q o (move w n (w.k+d) r t)) a
    (fun d hd => h.detail hd hx ht hu) 0 cut (Nat.zero_le _)
  simpa only [detailCost, Larger.keepRows, compact, Nat.min_zero, Finset.sum_range_zero, Nat.sub_zero] using eq

theorem poolOK (k r : ℕ) (i : Bool) (cut : ℕ) :
    Sound (poolCost B v s u b n p k r i cut)
      (Larger.poolRows u b n bits N A k r i P (n+1) - Larger.poolRows u b n bits N A k r i P cut) := by
  have eq := segmentOK B v s u b n k i (Packed.pool u b n k r)
    (fun d => p.other n (k+d) r) bits
    (fun d o _ j => P o j (min (n-j) (r+(k+d-j)))) a
    (fun d hd => h.other hd r) (min (n+1) cut) (n+1) (min_le_left _ _)
  simpa only [poolCost, Larger.poolRows, compact,
    show min (n+1) (min (n+1) cut) = min (n+1) cut by omega] using eq

#print axioms detailOK
#print axioms poolOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
