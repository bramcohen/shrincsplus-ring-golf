import SignLogCapAlternation2752
import SignLogCapNondraw2752

/-! See docs/reduction/SignLogCapFreshList2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open Uniform2752.GiveUp.LogRows.Orders (Root stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {xs ys : List RowLabel} {j : Nat} {x : RowLabel} {tag : RowLabel → Fin 128}

structure NewEntry (tag : RowLabel → Fin 128) (xs : List RowLabel) (j : Nat) (x : RowLabel) : Prop where
  item : xs[j]? = some x
  append : xs.take (j+1) = xs.take j ++ [x]
  fresh : x ∉ xs.take j
  cap : (group tag (tag x) (xs.take j ++ [x])).length ≤ 256

def BoundedGroups (tag : RowLabel → Fin 128) (xs : List RowLabel) :=
  ∀ y, (group tag (tag y) xs).length ≤ 256

theorem BoundedGroups.entry (b : BoundedGroups tag xs) (distinct : xs.Nodup)
    (item : xs[j]? = some x) : NewEntry tag xs j x := by
  have app : xs.take (j+1) = xs.take j ++ [x] := by rw [List.take_add_one,item]; rfl
  have sub := List.take_sublist (j+1) xs
  rw [app] at sub
  refine ⟨item,app,?_,Nat.le_trans (sub.filter (fun z => decide (tag z = tag x))).length_le (b x)⟩
  intro mem
  exact (List.nodup_append.mp (distinct.sublist sub)).2.2 x mem x (by simp) rfl

structure StoppedLists (r : Root) (tag : RowLabel → Fin 128) (xs ys : List RowLabel) : Prop where
  left : r.left = xs.take ((stopStep xs ys + 1)/2)
  right : r.right = ys.take (stopStep xs ys/2)
  leftUnique : xs.Nodup
  rightUnique : ys.Nodup
  leftCap : BoundedGroups tag xs
  rightCap : BoundedGroups tag ys
  agree : Agrees r tag

variable {r : Root}

theorem StoppedLists.even (a : StoppedLists r tag xs ys) (h : 2*j < stopStep xs ys) :
    ∃ x, r.left[j]? = some x ∧ NewEntry tag xs j x ∧
      r.left.take j = xs.take j ∧ r.right.take j = ys.take j := by
  have lt : j < xs.length := by unfold stopStep at h; omega
  have item : xs[j]? = some xs[j] := List.getElem?_eq_getElem lt
  refine ⟨_,?_,a.leftCap.entry a.leftUnique item,?_,?_⟩
  · rw [a.left,List.getElem?_take,if_pos (by omega),item]
  · rw [a.left,List.take_take,Nat.min_eq_left (by omega)]
  · rw [a.right,List.take_take,Nat.min_eq_left (by omega)]

theorem StoppedLists.odd (a : StoppedLists r tag xs ys) (h : 2*j+1 < stopStep xs ys) :
    ∃ y, r.right[j]? = some y ∧ NewEntry tag ys j y ∧
      r.right.take j = ys.take j ∧ r.left.take (j+1) = xs.take (j+1) := by
  have lt : j < ys.length := by unfold stopStep at h; omega
  have item : ys[j]? = some ys[j] := List.getElem?_eq_getElem lt
  refine ⟨_,?_,a.rightCap.entry a.rightUnique item,?_,?_⟩
  · rw [a.right,List.getElem?_take,if_pos (by omega),item]
  · rw [a.right,List.take_take,Nat.min_eq_left (by omega)]
  · rw [a.left,List.take_take,Nat.min_eq_left (by omega)]

theorem StoppedLists.doneLeft (a : StoppedLists r tag xs ys) (h : stopStep xs ys ≤ 2*j) :
    r.left[j]? = none := by
  rw [a.left,List.getElem?_take,if_neg (by omega)]

theorem StoppedLists.doneRight (a : StoppedLists r tag xs ys) (h : stopStep xs ys ≤ 2*j+1) :
    r.right[j]? = none := by
  rw [a.right,List.getElem?_take,if_neg (by omega)]

end Alias29.U2752.LogHeads.Bucket
