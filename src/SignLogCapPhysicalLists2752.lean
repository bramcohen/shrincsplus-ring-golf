import SignLogCapFreshList2752

/-! See docs/reduction/SignLogCapPhysicalLists2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open Uniform2752.GiveUp.LogRows.Orders (RootModel rootAgree width)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.CapRowBounds (rowMod)
open Alias29.Shortage (Ans)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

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

end Alias29.U2752.LogHeads.Bucket
