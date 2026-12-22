import Uniform2754ChainLateProofDpDirectCosts
import Uniform2754ChainLateProofDpDirectWitness

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
open Contacts Paths
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable (T : Bank) (v s u b n : ℕ) (p : _root_.Uniform2754.DirectKernel.Page)
  {N : ℕ} {A : Deck}

def advance (C : Switches) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n ∧ w.tx ≤ 2 ∧ w.ty ≤ 2 then
    raiseValue (Packed.scale u b n 1)
      (add (detailCost T v s u b n p w i (C b i w)) (poolCost T v s u b n p w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (poolCost T v s u b n p k r i 0) else none

theorem advanceOK (C : Switches) (hu : Width u) (hn : n ≤ N)
    (a : Agrees A N u b) {B : Deck} (d : Agrees B n u b) {S : Sheet}
    (rates : Certified T v s n N A)
    (h : _root_.Uniform2754.DirectKernel.Matches v n p (keptAt S.kept) S.other) (bits : ℕ) :
    Checks (advance T v s u b n p C) (nextSheet u b n bits B C S) := by
  constructor
  · intro i w
    simp only [advance]
    split
    · rename_i hw
      rw [Larger.oneCharge u b n bits N A (Packed.denPos hu b) a hn d C S i w hw.1]
      apply raiseValueOK
      exact addOK (detailOK T v s u b n p rates h bits w i _ (by omega) hw.2.1 hw.2.2) (poolOK T v s u b n p rates h bits _ _ _ _)
    exact fun _ e => nomatch e
  intro i k r
  simp only [advance]
  split
  · rename_i hw
    simp only [nextSheet,usePool,hw,if_true]
    apply raiseValueOK
    rw [←Kernel.fallbackEq (Packed.denPos hu b) d bits k r i false _ _ hw,
      Larger.fallbackEq (Packed.denPos hu b) a hn bits k r i false _ _ hw,Larger.poolRowsEq]
    exact poolOK T v s u b n p rates h bits k r i 0
  exact fun _ e => nomatch e

/-- The hint table only supplies addresses. The previous block must already
have been checked, and the mask of each packet must be justified against it. -/
theorem step (C : Switches) (hu : Width u) (hn : n ≤ N)
    (a : Agrees A N u b) {B : Deck} (d : Agrees B n u b)
    {S : Sheet} {P : PartialPage} (h : Checks P S) {F : Index.Block}
    (ok : Index.Accepted F P) {refs : Hints} {addr : ℕ}
    (w : Verified F refs v addr n) (rates : Certified T v s n N A) (bits extra : ℕ) :
    Checks (pad (advance T v s u b n refs.page C) extra)
      (spare (nextSheet u b n bits B C (boosted S)) extra) := by
  apply padOK
  exact advanceOK T v s u b n refs.page C hu hn a d (S := boosted S) rates
    (verifiedOK h.left h.right ok w) bits

#print axioms step
#print axioms advanceOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.PacketRows
