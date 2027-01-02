import Uniform2754IncompleteD1MaskRoute
import Uniform2754IncompleteD1Pascal
import Uniform2754IncompleteD1UniformStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
noncomputable section
open Finset
open scoped Classical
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

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem partLength {ms : List ℕ} {part : Marks} (hp : part ∈ splitMarks ms) :
    part.active.length ≤ ms.length := by
  induction ms generalizing part with
  | nil =>
    simp [splitMarks] at hp
    subst part
    simp
  | cons a ms ih =>
    rw [splitMarks,List.mem_flatMap] at hp
    obtain ⟨rest,hr,h⟩ := hp
    have le := ih hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp only [List.length_cons] <;> omega

theorem groupParts (xs : List Marks) (n : ℕ) (g : Marks → ℚ)
    (size : ∀ x ∈ xs, x.active.length ≤ n) :
    (xs.map g).sum = ∑ h ∈ range (n+1),
      ((xs.filter (fun x => x.active.length == h)).map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le := size x (by simp)
    have eq (h : ℕ) :
        (((x::xs).filter (fun y => y.active.length == h)).map g).sum =
        (if x.active.length = h then g x else 0) +
          ((xs.filter (fun y => y.active.length == h)).map g).sum := by
      by_cases e : x.active.length = h <;> simp [e]
    rw [sum_congr rfl (fun h _ => eq h),sum_add_distrib,List.map_cons,List.sum_cons,
      ih (fun y hy => size y (List.mem_cons_of_mem _ hy))]
    simp [mem_range,Nat.lt_succ_of_le le]

theorem exchangeBinomial {α : Type} (xs : List α) (n : ℕ) (g : α → ℕ → ℚ) :
    (xs.map fun x => binomial n (g x)).sum =
      binomial n (fun j => (xs.map fun x => g x j).sum) := by
  induction xs with
  | nil => simp [binomial]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,binomial_add]

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def maskModes (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (h j : ℕ) :=
  if t == r.last && j+h != s.center then 0 else
    ((uniformMoves r t s (j+h)).map fun v =>
      (v.weight : ℚ) / 2^v.shift *
        ((maskRoutes (t%4) (min s.center 4) h v.check m).map
          (maskPay p r t f (target r t s {} v))).sum).sum

theorem maskThin (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m part : Marks) (h j : ℕ) (sel : part.active.length = h) :
    afterThin p r t f (masked s m) part j =
      if t == r.last && j+h != s.center then 0 else
        ((uniformMoves r t s (j+h)).map
          (reward p r t f (masked s m) (quietMarks (masked s m) part))).sum := by
  simp only [afterThin,sel,show (masked s m).center = s.center from rfl,
    show (masked s m).pending = s.pending from rfl,maskedMoves,uniformMoves,sum_bind,quietMarks]

theorem maskModesEq (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (m : Marks) (h j : ℕ) :
    ((partitionMarks m h).map fun part =>
      afterThin p r t f (masked s m) part j).sum = maskModes p r t f s m h j := by
  unfold maskModes
  let cost := fun part => reward p r t f (masked s m) (quietMarks (masked s m) part)
  let vs := uniformMoves r t s (j+h)
  have eq : (partitionMarks m h).map (fun part => afterThin p r t f (masked s m) part j) =
      (partitionMarks m h).map (fun part =>
        if t == r.last && j+h != s.center then (0:ℚ) else (vs.map (cost part)).sum) := by
    apply List.map_congr_left
    intro part hp
    exact maskThin _ _ _ _ _ _ _ _ _ (beq_iff_eq.mp (List.mem_filter.mp hp).2)
  rw [eq]
  split
  · simp
  rw [exchangeLists (partitionMarks m h) vs cost]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact maskPaySum _ _ _ _ _ _ _ _

end LoadFamily
end Prefix
end
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

theorem maskStep (p : Price) (r : Row) (t : ℕ) (f : State → ℚ) (source : State) (m : Marks) :
    step p r t f (masked source m) =
      let s := source.reset r t
      ∑ h ∈ range (m.active.length+1),
        binomial (s.center-m.active.length) (maskModes p r t f s m h) := by
  let s := source.reset r t
  let n := s.center-m.active.length
  let g := afterThin p r t f (masked s m)
  have first : step p r t f (masked source m) =
      ((splitMarks m.active).map fun part => binomial n (g part)).sum := by
    rw [step_nested p r t f (masked s m) _ (maskedReset source m r t)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro part _
    exact listBinomial n (g part)
  rw [first,groupParts _ m.active.length _ (fun _ h => partLength h)]
  apply sum_congr rfl
  intro h _
  rw [exchangeBinomial]
  apply congrArg (binomial n)
  funext j
  exact maskModesEq p r t f s m h j

end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
