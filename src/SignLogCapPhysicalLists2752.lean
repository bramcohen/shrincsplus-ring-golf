import SignLogCapAlternation2752
import SignLogCapNondraw2752

namespace Alias29.U2752.LogHeads.Bucket
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

section
open Uniform2752.GiveUp.LogRows.Orders (Root stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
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
end

section
open Uniform2752.GiveUp.LogRows.Orders (RootModel rootAgree width)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.CapRowBounds (rowMod)
open Alias29.Shortage (Ans)
theorem rowRange (i : Fin 4) : 0 < rowMod i.val ∧ rowMod i.val ≤ 128 := by
  fin_cases i <;> decide

def rowTag (i : Fin 4) (x : RowLabel) : Fin 128 :=
  ⟨x.val % 2^120 % rowMod i.val,
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (rowRange i).1) (rowRange i).2⟩

theorem rowTag_eq (i : Fin 4) (x y : RowLabel) :
    rootAgree i x y = decide (rowTag i x = rowTag i y) := by
  unfold rootAgree
  by_cases eq : rowTag i x = rowTag i y
  · have same : x.val % 2^120 % rowMod i.val = y.val % 2^120 % rowMod i.val :=
      congrArg Fin.val eq
    rw [decide_eq_true same,decide_eq_true eq]
  · have ne : x.val % 2^120 % rowMod i.val ≠ y.val % 2^120 % rowMod i.val :=
      fun e => eq (Fin.ext e)
    rw [decide_eq_false ne,decide_eq_false eq]

theorem bounded_of_no_overflow (i : Fin 4) (xs : List RowLabel)
    (ok : ¬ ∃ b < rowMod i.val, 257 ≤
      (xs.filter (fun x => x.val % 2^120 % rowMod i.val = b)).length) :
    BoundedGroups (rowTag i) xs := by
  intro y
  have eq : (fun x => decide (rowTag i x = rowTag i y)) =
      (fun x : RowLabel => decide (x.val % 2^120 % rowMod i.val = (rowTag i y).val)) := by
    funext x
    exact (rowTag_eq i x y).symm
  rw [group,eq]
  exact Nat.le_of_not_lt (fun bad => ok ⟨(rowTag i y).val,Nat.mod_lt _ (rowRange i).1,bad⟩)

theorem physical_lists {Q V : Type} [DecidableEq Q] {i : Fin 4} (M : RootModel Q V i)
    (z : Q → Ans) (good : (M.rootOf z).Good i) (ok : ¬ M.ovfOf z) :
    ∃ xs ys, M.left.evalPhys z = some xs ∧ M.right.evalPhys z = some ys ∧
      xs.length ≤ width i.val ∧ ys.length ≤ width i.val ∧
      StoppedLists (M.rootOf z) (rowTag i) (xs.map M.toLabel) (ys.map M.toLabel) := by
  obtain ⟨xs,ys,left,right,nl,nr,_,_⟩ := M.good_no_twins z good
  have raw := M.rawPhys_some z xs ys left right
  have sizeL := (M.left.phys_spec z xs left).2.2
  have sizeR := (M.right.phys_spec z ys right).2.2
  rw [M.left_new] at sizeL
  rw [M.right_new] at sizeR
  refine ⟨xs,ys,left,right,sizeL,sizeR,?_⟩
  rw [RootModel.rootOf,raw]
  rw [RootModel.ovfOf,raw] at ok
  simp only [RootModel.ovfFromRaw] at ok
  exact ⟨rfl,rfl,nl.map M.toLabel.injective,nr.map M.toLabel.injective,
    bounded_of_no_overflow i _ (fun bad => ok (.inl bad)),
    bounded_of_no_overflow i _ (fun bad => ok (.inr bad)),rowTag_eq i⟩
end

end Alias29.U2752.LogHeads.Bucket
