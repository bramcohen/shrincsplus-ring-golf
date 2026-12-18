import Alias29QuickDiff
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.CDF _root_.Alias29.Transform
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
def fastRow (b v x y z w : ℕ) (e : Atom) :=
  let t := tuple4 x y z w
  let u := restrictTo b e t
  if visits b e t then cnt b (u 0) (u 1) (u 2) (u 3) * (e.copies * v^e.stay)
  else 0
def fastList (b v x y z w : ℕ) (l : List Atom) := (l.map (fastRow b v x y z w)).sum
def fastProduct (b v start boost k a c x y z w : ℕ) :=
  (fastList b v x y z w (aligned 0))^k *
  (fastList b v x y z w (cohort start boost false))^a *
  (fastList b v x y z w (cohort start boost true))^c
def fastGrid (b v start boost k a c : ℕ) (f : ℕ → ℕ) :=
  let n := cap b+2
  _root_.Alias29.Transform.total (fun x => _root_.Alias29.Transform.total (fun y => _root_.Alias29.Transform.total (fun z => _root_.Alias29.Transform.total (fun w =>
    quickDiff b f x y z w * (fastProduct b v start boost k a c x y z w : ℤ)) n) n) n) n
theorem fastList_eq (b v x y z w : ℕ) (l : List Atom)
    (h : ∀ i, tuple4 x y z w i ≤ cap b+1) :
    fastList b v x y z w l = evalList b v (tuple4 x y z w) l := by
  unfold fastList evalList
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  have lim : ∀ i, restrictTo b e (tuple4 x y z w) i ≤ cap b+1 := by
    intro i
    unfold restrictTo
    split
    · exact h i
    · exact le_rfl
  simp only [fastRow,rowAtom,cnt_eq b _ lim]
theorem fast_eq (b v start boost k a c : ℕ) (f : ℕ → ℕ) :
    fastGrid b v start boost k a c f =
    gridValue b f (productAt b v start boost k a c) := by
  simp only [fastGrid,gridValue,cube,_root_.Alias29.Transform.total_eq]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
    Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun w hw => ?_
  simp only [Finset.mem_range] at hx hy hz hw
  have h (i : Fin 4) : tuple4 x y z w i ≤ cap b+1 := by
    fin_cases i
    · exact Nat.le_of_lt_succ hx
    · exact Nat.le_of_lt_succ hy
    · exact Nat.le_of_lt_succ hz
    · exact Nat.le_of_lt_succ hw
  simp only [quickEq,fastProduct,productAt,fun l => fastList_eq b v x y z w l h]
#print axioms fast_eq
end Short2755.Primary.RootGame.Alias29.Paths
