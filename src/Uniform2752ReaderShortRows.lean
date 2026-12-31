import Uniform2752ReaderCarryLog
import Uniform2752ReaderDrawSplitLog
import Uniform2752ReaderShortCoupling

/-! ReaderShortListsLog2752 §§1–3. Assemble the four rows at their
actual source blocks. Paid rows need the nondraw outputs and coupling
only when the parent returned a tip record. Owner calls are unconditional.
The physical issue proof is separate from these R2 fields. -/
namespace Uniform2752.Reuse.Mask.LogRows
open ShrincsGolf Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
attribute [local irreducible] layoutDeep

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)

def paidLists {A : Type} {R : RowLayout D A} {H : Set D} (i : Fin 3)
    (s : Step R H i.val) (a : A) (x : D → Ans) (sp : DrawSplit (R.J a))
    (supply : s.tag hb a x ≠ none → UpperInput i sp) : Lists (i.val+1) sp :=
  if h : s.tag hb a x = none then inactive (s.carry hb a x) sp (by omega)
  else (supply h).lists (s.carry hb a x)

def topLists (d : Fin 412) (x : D → Ans) :=
  paidLists hb 2 (top hb C) d x (spTop hb d)

def suffixLists (s : Tail) (x : D → Ans) :=
  paidLists hb 1 (suffix hb C) s x (spSuffix hb s)

def branchLists (b : Branch) (x : D → Ans) :=
  paidLists hb 0 (branch hb C) b x (spBranch hb b)

def ownerLists (p : P) (x : D → Ans) (supply : OwnerInput (spOwner hb p)) :=
  supply.lists (ownerCarry hb C p x)

end
end Uniform2752.Reuse.Mask.LogRows
