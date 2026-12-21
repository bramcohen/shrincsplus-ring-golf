import Uniform2754IncompleteD1MaskRoute

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def maskPay (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (y : State) (x : Marks) : ℚ :=
  if closing r t then
    (p t (t == r.last) (x.active ++ x.retired) : ℚ) / unit * f (masked y {})
  else f (masked y x.sort)

theorem maskReward (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m part : Marks) (v : Move) :
    reward p r t f (masked s m) (quietMarks (masked s m) part) v =
      (v.weight : ℚ) / 2^v.shift * maskPay p r t f (target r t s {} v)
        (routeMarks (t%4) (min s.center 4) v.check m part) := by
  rw [reward,routeTarget,amount,multiplier,maskPay]
  simp only [routeUpdated]
  split <;> simp [mul_assoc]

theorem maskPaySum (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (h : ℕ) (v : Move) :
    ((partitionMarks m h).map fun part =>
      reward p r t f (masked s m) (quietMarks (masked s m) part) v).sum =
      (v.weight : ℚ) / 2^v.shift *
        ((maskRoutes (t%4) (min s.center 4) h v.check m).map
          (maskPay p r t f (target r t s {} v))).sum := by
  simp only [maskRoutes,mul_list_sum,List.map_map,Function.comp_def,maskReward]

theorem exchangeLists {α β : Type} (xs : List α) (ys : List β) (g : α → β → ℚ) :
    (xs.map fun x => (ys.map (g x)).sum).sum =
      (ys.map fun y => (xs.map fun x => g x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons,List.sum_cons] at ih ⊢
      rw [←add_assoc,add_right_comm _ ((ys.map (g x)).sum),add_assoc,ih]

#print axioms maskPaySum
#print axioms exchangeLists
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
