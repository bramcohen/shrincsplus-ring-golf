import Uniform2754ChainPrefixProofSparseSection
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000


noncomputable section
def raiseValue (D : ℕ) (v : Cell) := v.map (fun z => Packed.upward z D)
theorem raiseValueOK (D : ℕ) {v : Cell} {w : ℕ} (h : Sound v w) :
    Sound (raiseValue D v) (Packed.upward w D) := by
  cases v with
  | none => exact fun _ e => nomatch e
  | some z => rw [h z rfl];exact literal _

variable (u b n : ℕ) (A : Deck) (C : Switches) (P : PartialPage)

def advance : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1)
      (add (detailCost u b n n A P w i (C b i w)) (poolCost u b n n A P w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (poolCost u b n n A P k r i 0) else none

theorem advanceOK {S : Sheet} (h : Checks P S) (bits : ℕ) :
    Checks (advance u b n A C P) (nextSheet u b n bits A C S) := by
  constructor
  · intro i w
    simp only [advance]
    split
    · rename_i hw
      rw [keptAt u b n bits A C S i w hw]
      apply raiseValueOK
      exact addOK (detailOK u b n n A P h bits w i _) (poolOK u b n n A P h bits _ _ _ _)
    exact fun _ e => nomatch e
  intro i k r
  simp only [advance]
  split
  · rename_i hw
    simp only [nextSheet,usePool,hw,if_true]
    apply raiseValueOK
    rw [poolRowsEq]
    exact poolOK u b n n A P h bits k r i 0
  exact fun _ e => nomatch e

#print axioms advanceOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
