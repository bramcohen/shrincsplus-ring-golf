import Uniform2754ImagesSample
import Alias29ColumnFamilyHt
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage Alias29.Shortage.Keys
open Alias29.Images Alias29.Images.FieldTree.Sr
noncomputable section
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 35000

variable (D : Finset Query) (seed : BitVec 128)
def tipsAt (x : Input D) (l p : ℕ) : Leaves :=
  (htCtx l p ((List.range (Tree.htN l)).map (Family.Ht.nd l p seed (Final.table x.1)))).lv

def leaves (x : Input D) : Tips :=
  ⟨tipsAt D seed x 3 0,fun a => tipsAt D seed x 0 (Family.branchID a),
   fun b => tipsAt D seed x 1 (Family.tailID b),fun c => tipsAt D seed x 2 c.val⟩

theorem stable_leaf (x : Input D) (z : Above D) :
    Family.Ht.Agree (Final.table (reset D x z).1) (Final.table x.1) := by
  intro q e
  unfold Final.table Alias29.Contest.extend
  split
  next hd =>
    apply off D x z ⟨q,hd⟩
    intro h
    have w := selectors (q:=q) h
    simp only [Family.Ht.available,List.mem_cons,List.not_mem_nil,or_false] at e
    omega
  rfl

theorem stable_tips (x : Input D) (z : Above D) :
    tipsAt D seed (reset D x z) = tipsAt D seed x := by
  funext l p
  have h := funext (Family.Ht.stable l p (stable_leaf D x z) seed)
  unfold tipsAt
  rw [h]

theorem stable (x : Input D) (z : Above D) :
    leaves D seed (reset D x z) = leaves D seed x := by
  unfold leaves
  rw [stable_tips]
#print axioms stable
end
end Alias29.U2754.Images.Bank
