import SignLogCapPhysicalLists2752
import SignLogCapSweep2752

/-! See docs/reduction/SignLogCapHalfSteps2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (Root RootModel pack width stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.Stream (Model Complete)
open Alias29.Shortage (Ans)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {S U : Type} {r : Model S U} {h : Hash} {cut : MachineState → Prop}
    {root : Root} {i : Fin 4} {tag : RowLabel → Fin 128} {xs ys : List RowLabel}
    {I : Nat → S → Prop} {s : S}

structure RealDraws (r : Model S U) (h : Hash) (cut : MachineState → Prop)
    (i : Fin 4) (tag : RowLabel → Fin 128) (xs ys : List RowLabel) (I : Nat → S → Prop) : Prop where
  left : ∀ j, j < width i.val → 2*j < stopStep xs ys → ∀ x, NewEntry tag xs j x →
    ∀ s, I (2*j) s → ∃ B, Sweep r h cut (fun y => pack (x,y)) (I (2*j+1)) B ∧
      B s (group tag (tag x) (ys.take j))
  right : ∀ j, j < width i.val → 2*j+1 < stopStep xs ys → ∀ y, NewEntry tag ys j y →
    ∀ s, I (2*j+1) s → ∃ B, Sweep r h cut (fun x => pack (x,y)) (I (2*j+1+1)) B ∧
      B s (group tag (tag y) (xs.take (j+1)))

theorem RealDraws.dispatch (a : RealDraws r h cut i tag xs ys I)
    (lists : StoppedLists root tag xs ys) :
    Dispatch r h cut root i tag (fun n => I (min n (stopStep xs ys))) := by
  constructor
  · intro j small v init
    by_cases live : 2*j < stopStep xs ys
    · obtain ⟨x,item,entry,_,other⟩ := lists.even live
      rw [Nat.min_eq_left (Nat.le_of_lt live)] at init
      rw [item,other,Nat.min_eq_left (show 2*j+1 ≤ stopStep xs ys from live)]
      exact a.left j small live x entry v init
    · have stop := Nat.le_of_not_lt live
      rw [Nat.min_eq_right stop] at init
      rw [lists.doneLeft stop,Nat.min_eq_right (by omega : stopStep xs ys ≤ 2*j+1)]
      exact init
  · intro j small v init
    by_cases live : 2*j+1 < stopStep xs ys
    · obtain ⟨y,item,entry,_,other⟩ := lists.odd live
      rw [Nat.min_eq_left (Nat.le_of_lt live)] at init
      rw [item,other,Nat.min_eq_left (show 2*j+1+1 ≤ stopStep xs ys from live)]
      exact a.right j small live y entry v init
    · have stop := Nat.le_of_not_lt live
      rw [Nat.min_eq_right stop] at init
      rw [lists.doneRight stop,Nat.min_eq_right (by omega : stopStep xs ys ≤ 2*j+1+1)]
      exact init

theorem physical_complete {Q V : Type} [DecidableEq Q] (M : RootModel Q V i)
    (z : Q → Ans) (good : (M.rootOf z).Good i) (ok : ¬ M.ovfOf z) (clear : Clear cut)
    (body : ∀ l r', M.left.evalPhys z = some l → M.right.evalPhys z = some r' →
      l.length ≤ width i.val → r'.length ≤ width i.val →
      ∃ J, RealDraws r h cut i (rowTag i) (l.map M.toLabel) (r'.map M.toLabel) J ∧ J 0 s) :
    Complete r s ((M.rootOf z).order i) := by
  obtain ⟨l,r',left,right,ls,rs,lists⟩ := physical_lists M z good ok
  obtain ⟨J,walk,init⟩ := body l r' left right ls rs
  apply (walk.dispatch lists).complete clear lists.agree
  rw [Nat.min_eq_left (Nat.zero_le _)]
  exact init

end
end Alias29.U2752.LogHeads.Bucket
