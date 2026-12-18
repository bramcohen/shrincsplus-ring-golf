import Uniform2754ChainPrefixProofTriangle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open _root_.Alias29.Radix

namespace Larger
variable {n u b N : ℕ} {A : Deck}
def retained (u b n bits N : ℕ) (A : Deck) (w : Window) (i : Bool) (Q : Schedule) (cut : ℕ) :=
  Packed.branch u b n w.k (Packed.detail u b n w) (fun e l =>
    if e+l < cut then applyPacked A bits N w.k (e+l) i
      (fun o a s => Q o (move w n (w.k+(e+l)) s a)) e else 0)

def fallback (u b n bits N : ℕ) (A : Deck) (k r : ℕ) (i : Bool) (P : Reserve) (cut : ℕ) :=
  Packed.branch u b n k (Packed.pool u b n k r) (fun e l =>
    if e+l < cut then 0 else applyPacked A bits N k (e+l) i
      (fun o _ s => P o s (min (n-s) (r+(k+(e+l)-s)))) e)

theorem retainedEq (hd : 0 < den u b) (ok : Agrees A N u b) (hn : n ≤ N)
    (bits : ℕ) (w : Window) (i j : Bool) (Q : Schedule) (cut : ℕ)
    (hw : w.k+w.x+w.y+w.z ≤ n) :
    Packed.low u b n w i j (detailTable Q) cut = retained u b n bits N A w i Q cut := by
  have len := fineSize u b n w hw
  rw [←Packed.detailEq u b n w hd,List.length_map] at len
  refine sameBranch hd _ (by omega) _ _ ?_
  intro e l h
  split
  · rw [byPacket ok bits w.k e l i _ (h.trans hn),←Nat.add_assoc]
    exact exactFine _ _ _ _ _ _ _ _ _ _ (by omega)
  rfl

theorem fallbackEq (hd : 0 < den u b) (ok : Agrees A N u b) (hn : n ≤ N)
    (bits k r : ℕ) (i j : Bool) (P : Reserve) (cut : ℕ) (hw : k+r ≤ n) :
    Packed.high u b n k r i j (poolTable P) cut = fallback u b n bits N A k r i P cut := by
  have len := coarseSize u b k r n hw
  rw [←Packed.poolEq u b n k r hd,List.length_map] at len
  refine sameBranch hd _ (by omega) _ _ ?_
  intro e l h
  split
  · rfl
  rw [byPacket ok bits k e l i _ (h.trans hn),←Nat.add_assoc]
  exact exactPool _ _ _ _ _ _ _ _ _ _ _ (by omega)

variable (u b n bits N : ℕ) (A : Deck)

def keepRows (w : Window) (i : Bool) (Q : Schedule) (cut : ℕ) :=
  compact u b n w.k (Packed.detail u b n w) cut (fun e l =>
    applyPacked A bits N w.k (e+l) i
      (fun o a s => Q o (move w n (w.k+(e+l)) s a)) e)

def poolRows (k r : ℕ) (i : Bool) (P : Reserve) (cut : ℕ) :=
  compact u b n k (Packed.pool u b n k r) cut (fun e l =>
    applyPacked A bits N k (e+l) i
      (fun o _ s => P o s (min (n-s) (r+(k+(e+l)-s)))) e)

theorem keepRowsEq (w : Window) (i : Bool) (Q : Schedule) (cut : ℕ) :
    retained u b n bits N A w i Q cut = keepRows u b n bits N A w i Q cut := by
  exact leftCut u b n w.k (Packed.detail u b n w) cut (fun e l =>
    applyPacked A bits N w.k (e+l) i
      (fun o a s => Q o (move w n (w.k+(e+l)) s a)) e)

theorem poolRowsEq (k r : ℕ) (i : Bool) (P : Reserve) (cut : ℕ) :
    fallback u b n bits N A k r i P cut = poolRows u b n bits N A k r i P (n+1) -
        poolRows u b n bits N A k r i P cut := by
  exact rightCut u b n k (Packed.pool u b n k r) cut (fun e l =>
    applyPacked A bits N k (e+l) i
      (fun o _ s => P o s (min (n-s) (r+(k+(e+l)-s)))) e)


theorem oneCharge (hd : 0 < den u b) (ok : Agrees A N u b) (hn : n ≤ N)
    {D : Deck} (d : Agrees D n u b) (C : Switches) (S : Sheet) (i : Bool) (w : Window)
    (hw : w.k+w.x+w.y+w.z ≤ n) :
    (nextSheet u b n bits D C S).kept i w =
    Packed.upward (keepRows u b n bits N A w i S.kept (C b i w) +
      (poolRows u b n bits N A w.k (w.x+w.y+w.z) i S.other (n+1) -
       poolRows u b n bits N A w.k (w.x+w.y+w.z) i S.other (C b i w))) (Packed.scale u b n 1) := by
  have h : w.k+(w.x+w.y+w.z) ≤ n := by omega
  simp only [nextSheet,useFine,usePool,hw,if_true,h]
  rw [←Kernel.retainedEq hd d bits w i false _ _ hw,retainedEq hd ok hn bits w i false _ _ hw,
    ←Kernel.fallbackEq hd d bits _ _ i false _ _ h,fallbackEq hd ok hn bits _ _ i false _ _ h,
    keepRowsEq,poolRowsEq]

#print axioms oneCharge
end Larger

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel

