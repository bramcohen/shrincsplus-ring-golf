import Alias29ColumnSeries
import Alias29ColumnReplay
namespace Alias29.Shortage.Replay
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
section
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open scoped Classical
theorem decode_iff (x y : Ans) :
    decode x = decode y ↔ merkleNodeOf x = merkleNodeOf y := by
  constructor
  · intro e
    exact same_right (congrArg (fun a => (⟨number a,(components a).1⟩ : Top.Right)) e)
  · intro e
    have eq : number (decode x) = number (decode y) := by rw [Short2755.Primary.RootGame.Alias29.Column.num,Short2755.Primary.RootGame.Alias29.Column.num,e]
    apply Prod.ext
    · apply Fin.ext
      rw [←(components _).2.1,←(components (decode y)).2.1,eq]
    · apply Fin.ext
      rw [←(components _).2.2,←(components (decode y)).2.2,eq]

theorem mapCount {I X : Type} [DecidableEq X] (f : I → X)
    (b : I → I → Bool) (e : ∀ i j, b i j = decide (f i = f j)) (book : List I) (i : I) :
    (book.filter (b i)).length = (book.map f).count (f i) := by
  rw [List.count_eq_countP,List.countP_eq_length_filter,List.filter_map,List.length_map]
  have eq : b i = ((fun x => x == f i) ∘ f) := by
    funext j
    rw [e,Bool.eq_iff_iff]
    simp only [Function.comp_apply,decide_eq_true_eq,beq_iff_eq]
    exact eq_comm
  rw [eq]

def val (z : Sites → Ans) (i : Sites) := merkleNodeOf (z i)
theorem fromReplay (side : Top.Side Sites) (z : Sites → Ans) (xs : List Sites)
    (p : (Top.complete side xs).Perm (side.forced xs.length)) :
    (Top.batch side (view (map decode z)).equal xs).map (val z) =
      lon ((side.forced xs.length).map (val z)) ((side.candidates xs.length).map (val z)) := by
  have e (i j : Sites) : (view (map decode z)).equal i j = decide (val z i = val z j) := by
    change decide (decode (z i) = decode (z j)) = _
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact decode_iff _ _
  rw [filtered _ _ _ p,lon,List.filter_map]
  simp only [Function.comp,mapCount (val z) _ e]
  rfl
#print axioms fromReplay
end

open ShrincsGolfCandidate.Match (prs)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree
open scoped Classical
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
