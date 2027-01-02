import Uniform2754ChainPrefixProofSparseRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
noncomputable section
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace Higher
variable (u b n N : ℕ) (A : Deck) (C : Switches) (P : PartialPage)

def advance : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1)
      (add (detailCost u b n N A P w i (C b i w)) (poolCost u b n N A P w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (poolCost u b n N A P k r i 0) else none

theorem advanceOK (hu : Width u) (hn : n ≤ N)
    (a : Agrees A N u b) {B : Deck} (d : Agrees B n u b) {S : Sheet} (h : Checks P S) (bits : ℕ) :
    Checks (advance u b n N A C P) (nextSheet u b n bits B C S) := by
  constructor
  · intro i w
    simp only [advance]
    split
    · rename_i hw
      rw [Larger.oneCharge u b n bits N A (Packed.denPos hu b) a hn d C S i w hw]
      apply raiseValueOK
      exact addOK (detailOK u b n N A P h bits w i _) (poolOK u b n N A P h bits _ _ _ _)
    exact fun _ e => nomatch e
  intro i k r
  simp only [advance]
  split
  · rename_i hw
    simp only [nextSheet,usePool,hw,if_true]
    apply raiseValueOK
    rw [←Kernel.fallbackEq (Packed.denPos hu b) d bits k r i false _ _ hw,
      Larger.fallbackEq (Packed.denPos hu b) a hn bits k r i false _ _ hw,Larger.poolRowsEq]
    exact poolOK u b n N A P h bits k r i 0
  exact fun _ e => nomatch e

end Higher
end
noncomputable section
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace Higher
variable (u n N : ℕ) (b : Fin 11) (bits : ℕ) (A B : ℕ → Deck) (C : Switches)
def ticket (F : Cache) (P : PartialPage) (v j : ℕ) :=
  accept (pad (advance u j n N (A j) C (raisePage P)) v) (F j).1 (F j).2

def audit (F : Cache) (P : PartialPage) (v : ℕ) : ℕ → Bool
  | 0 => true
  | d+1 => audit F P v d &&
      ticket u n N A C F (if d=0 then P else loadStep F (b.val-d)) v (b.val-(d+1))

variable {P : PartialPage} {S : Sheet} {F : Cache}
  (hu : Width u) (hn : n ≤ N) (a : ∀ j, j < b.val → Agrees (A j) N u j)
  (z : ∀ j, j < b.val → Agrees (B j) n u j)
  (h : Checks P S)
include hu hn a z h

theorem checkRun (d : ℕ) (hd : d≤b.val)
    (ok : audit u n N b A C F P 0 d = true) :
    Checks (cached b F P d) (runSheet u n b bits B C S d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [audit,Bool.and_eq_true] at ok
    have next := advanceOK u (b.val-(d+1)) n N (A (b.val-(d+1))) C _ hu hn (a (b.val-(d+1)) (by omega)) (z _ (by omega)) (raiseOK (ih (by omega) ok.1)) bits
    have row := storeRows (padOK next 0) (F:=(F (b.val-(d+1))).1) (G:=(F (b.val-(d+1))).2) ok.2
    rw [runSheet]
    exact row

theorem checkBatched (v d : ℕ) (hd : d≤b.val)
    (ok : audit u n N b A C F P v d = true) :
    Checks (cached b F P d) (batchedRun u n b bits B C v S d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [audit,Bool.and_eq_true] at ok
    have next := advanceOK u (b.val-(d+1)) n N (A (b.val-(d+1))) C _ hu hn (a (b.val-(d+1)) (by omega)) (z _ (by omega)) (raiseOK (ih (by omega) ok.1)) bits
    rw [batchedRun]
    exact storeRows (padOK next v) (F:=(F (b.val-(d+1))).1) (G:=(F (b.val-(d+1))).2) ok.2

end Higher
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
