import Uniform2754ChainPrefixProofMatRow
import Uniform2754ChainPrefixProofCompress
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {n u b : ℕ} {A : Deck}

theorem sameBranch {k : ℕ} (hd : 0 < den u b) (L : List Packed.Pair) (hL : k+L.length ≤ n)
    (H G : ℕ → ℕ → ℕ) (eq : ∀ e l, k+e+l ≤ n → H e l = G e l) :
    Packed.branch u b n k L H = Packed.branch u b n k L G := by
  let F (e l : ℕ) := (H e l:ℚ)/denominator b (k+e+l)/1
  have left := Packed.branchEq u b n k 1 L H F hd hL (fun _ _ _ => rfl)
  have right := Packed.branchEq u b n k 1 L G F hd hL
    (by intro e l h;unfold F;rw [eq e l h,Nat.cast_one])
  have hr := (limits b).1
  have pos : (Packed.scale u b n 1:ℚ) ≠ 0 := by unfold Packed.scale denominator;positivity
  exact_mod_cast (div_left_inj' pos).mp (left.symm.trans right)

def retained (u b n bits : ℕ) (A : Deck) (w : Window) (i : Bool) (Q : Schedule) (cut : ℕ) :=
  Packed.branch u b n w.k (Packed.detail u b n w) (fun e l =>
    if e+l < cut then applyPacked A bits n w.k (e+l) i
      (fun o a s => Q o (move w n (w.k+(e+l)) s a)) e else 0)

def fallback (u b n bits : ℕ) (A : Deck) (k r : ℕ) (i : Bool) (P : Reserve) (cut : ℕ) :=
  Packed.branch u b n k (Packed.pool u b n k r) (fun e l =>
    if e+l < cut then 0 else applyPacked A bits n k (e+l) i
      (fun o _ s => P o s (min (n-s) (r+(k+(e+l)-s)))) e)

theorem retainedEq (hd : 0 < den u b) (ok : Agrees A n u b)
    (bits : ℕ) (w : Window) (i j : Bool) (Q : Schedule) (cut : ℕ)
    (hw : w.k+w.x+w.y+w.z ≤ n) :
    Packed.low u b n w i j (detailTable Q) cut = retained u b n bits A w i Q cut := by
  have len := fineSize u b n w hw
  rw [←Packed.detailEq u b n w hd,List.length_map] at len
  refine sameBranch hd _ (by omega) _ _ ?_
  intro e l h
  split
  · rw [byPacket ok bits w.k e l i _ h,←Nat.add_assoc]
    exact exactFine _ _ _ _ _ _ _ _ _ _ (by omega)
  rfl

theorem fallbackEq (hd : 0 < den u b) (ok : Agrees A n u b)
    (bits k r : ℕ) (i j : Bool) (P : Reserve) (cut : ℕ) (hw : k+r ≤ n) :
    Packed.high u b n k r i j (poolTable P) cut = fallback u b n bits A k r i P cut := by
  have len := coarseSize u b k r n hw
  rw [←Packed.poolEq u b n k r hd,List.length_map] at len
  refine sameBranch hd _ (by omega) _ _ ?_
  intro e l h
  split
  · rfl
  rw [byPacket ok bits k e l i _ h,←Nat.add_assoc]
  exact exactPool _ _ _ _ _ _ _ _ _ _ _ (by omega)

#print axioms retainedEq
#print axioms fallbackEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
