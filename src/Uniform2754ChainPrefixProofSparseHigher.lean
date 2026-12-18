import Uniform2754ChainPrefixProofSparseRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000


noncomputable section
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

#print axioms advanceOK
end Higher
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse

