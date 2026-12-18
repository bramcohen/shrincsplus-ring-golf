import Alias29ColumnSeries
import Alias29ColumnBatch
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match (prs)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

def rval (y : Top.Right) : Node := BitVec.ofNat 129 y.val
theorem rval_nat (y : Top.Right) : (rval y).toNat = y.val := by
  rw [rval,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (y.isLt.trans (by decide +kernel : Alt131.radix < 2^129))]
theorem rval_inj : Function.Injective rval := by
  intro a b e
  exact Fin.ext ((rval_nat a).symm.trans ((congrArg BitVec.toNat e).trans (rval_nat b)))
theorem rval_right (a : Ans) : rval (asRight a) = merkleNodeOf a := by
  apply BitVec.eq_of_toNat_eq
  rw [rval_nat,right_val]
variable (z : Sites → Ans)
def vis := view (map decode z)
def restore := Prod.map (val z) rval
theorem agrees (i : Sites) (y : Top.Right) :
    Top.agree (vis z) (i,y) = Sr.agree 19 (val z i) (rval y) := by
  rw [Bool.eq_iff_iff]
  change decide ((decode (z i)).1.val = y.val % 524288) = true ↔ _
  unfold Sr.agree val
  rw [decide_eq_true_eq,beq_iff_eq,rval_nat,←(components (decode (z i))).2.1,
      Short2755.Primary.RootGame.Alias29.Column.num]
  rfl
theorem first_eq (xs : List Sites) (ys : List Top.Right) :
    (Top.first (vis z) xs ys).map (restore z) =
    (prs (Sr.agree 19) (xs.map (val z)) (ys.map rval)).head? := by
  rw [Top.first,←List.head?_filter,←List.head?_map,prs,List.filter_flatMap,List.map_flatMap,List.flatMap_map]
  congr 2
  funext i
  simp only [List.filter_map,List.map_map,Function.comp_def,agrees,restore,Prod.map_apply]

theorem twin (i : Sites) (xs : List Sites) :
    xs.any ((vis z).equal i) = true ↔ val z i ∈ xs.map (val z) := by
  rw [List.any_eq_true,List.mem_map]
  apply exists_congr
  intro j
  change j ∈ xs ∧ decide (decode (z i) = decode (z j)) = true ↔ _
  rw [decide_eq_true_eq,decode_iff]
  exact and_congr_right (fun _ => eq_comm)
#print axioms first_eq
end
end Alias29.Shortage.Replay
