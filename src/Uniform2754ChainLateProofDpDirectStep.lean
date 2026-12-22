import Uniform2754ChainLateProofDpDirectContract
import Uniform2754ChainPrefixProofIndexRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Grouped
open Finset Contacts Paths
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/- The split width s affects only the packed computation. The semantic
sheet can use any bits, independently of s. -/
variable (s : ℕ)
variable (u b n N : ℕ) (A : Deck)

section
variable (P : PartialPage)
def detailCost (w : Window) (i : Bool) (cut : ℕ) :=
  segment u b n w.k (Packed.detail u b n w) 0 cut (fun e l =>
    contract s A N w.k e l i (fun o a s => P.kept o (move w n (w.k+(e+l)) s a)))

def poolCost (k r : ℕ) (i : Bool) (cut : ℕ) :=
  segment u b n k (Packed.pool u b n k r) (min (n+1) cut) (n+1) (fun e l =>
    contract s A N k e l i (fun o _ s => P.other o s (min (n-s) (r+(k+(e+l)-s)))))

variable {S : Sheet} (h : Checks P S) (bits : ℕ)
include h

theorem detailOK (w : Window) (i : Bool) (cut : ℕ) :
    Sound (detailCost s u b n N A P w i cut)
      (Larger.keepRows u b n bits N A w i S.kept cut) := by
  unfold detailCost Larger.keepRows
  apply initialOK
  intro e l
  exact contractOK s _ _ _ _ _ _ _ _ _ (fun o a s => h.left o _)

theorem poolOK (k r : ℕ) (i : Bool) (cut : ℕ) :
    Sound (poolCost s u b n N A P k r i cut)
      (Larger.poolRows u b n bits N A k r i S.other (n+1) -
       Larger.poolRows u b n bits N A k r i S.other cut) := by
  have eq : Larger.poolRows u b n bits N A k r i S.other cut =
      Larger.poolRows u b n bits N A k r i S.other (min (n+1) cut) := by
    simp only [Larger.poolRows,compact,show min (n+1) (min (n+1) cut) = min (n+1) cut by omega]
  rw [eq]
  unfold poolCost Larger.poolRows
  refine segmentOK _ _ _ _ _ ?_ _ _ (min_le_left _ _)
  intro e l
  exact contractOK s _ _ _ _ _ _ _ _ _ (fun o a s => h.right o _ _)

end

def advance (C : Switches) (P : PartialPage) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1)
      (add (detailCost s u b n N A P w i (C b i w)) (poolCost s u b n N A P w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (poolCost s u b n N A P k r i 0) else none

theorem advanceOK (C : Switches) (P : PartialPage) (hu : Width u) (hn : n ≤ N)
    (a : Agrees A N u b) {B : Deck} (d : Agrees B n u b) {S : Sheet} (h : Checks P S) (bits : ℕ) :
    Checks (advance s u b n N A C P) (nextSheet u b n bits B C S) := by
  constructor
  · intro i w
    simp only [advance]
    split
    · rename_i hw
      rw [Larger.oneCharge u b n bits N A (Packed.denPos hu b) a hn d C S i w hw]
      apply raiseValueOK
      exact addOK (detailOK s u b n N A P h bits w i _) (poolOK s u b n N A P h bits _ _ _ _)
    exact fun _ e => nomatch e
  intro i k r
  simp only [advance]
  split
  · rename_i hw
    simp only [nextSheet,usePool,hw,if_true]
    apply raiseValueOK
    rw [←Kernel.fallbackEq (Packed.denPos hu b) d bits k r i false _ _ hw,
      Larger.fallbackEq (Packed.denPos hu b) a hn bits k r i false _ _ hw,Larger.poolRowsEq]
    exact poolOK s u b n N A P h bits k r i 0
  exact fun _ e => nomatch e

/-- A block may be checked in smaller sections by proving the two
components of Index.Accepted separately. -/
theorem readStep (C : Switches) {P : PartialPage} (hu : Width u) (hn : n ≤ N)
    (a : Agrees A N u b) {B : Deck} (d : Agrees B n u b) {S : Sheet}
    (h : Checks P S) (bits v : ℕ) {F : Index.Block}
    (ok : Index.Accepted F (pad (advance s u b n N A C (raisePage P)) v)) :
    Checks (Index.readRows F) (spare (nextSheet u b n bits B C (boosted S)) v) := by
  have next : Checks (advance s u b n N A C (raisePage P))
      (nextSheet u b n bits B C (boosted S)) :=
    advanceOK s u b n N A C (raisePage P) hu hn a d (raiseOK h) bits
  exact Index.readOK (b := F) (padOK next v) ok

#print axioms advanceOK
#print axioms readStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Grouped
