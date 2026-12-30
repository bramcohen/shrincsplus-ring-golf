import HeavyEarlyMove2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open LoadFamily
variable {r : Row} {t : ℕ} {s : State}

abbrev Matrix := ℕ → Check → ℕ → Prices

def column (r : Row) (t k : ℕ) (m part : Marks) (w : ℕ) : Matrix :=
  fun i c j => cost r t k j c m part (w * mult (k-m.active.length) part.active.length i)

def evalMove (r : Row) (t : ℕ) (s : State) (f : State → ℚ) (p : Matrix)
    (i : ℕ) (v : Move) :=
  factor v * linear r (t+1) (dest r t s v) (p i v.check v.center) f

def eval (r : Row) (t : ℕ) (s : State) (f : State → ℚ) (p : Matrix) :=
  ((List.range (s.center+1)).map fun i =>
    ((uniformMoves r t s i).map (evalMove r t s f p i)).sum).sum

theorem column_eq (op : closing r t = false) (cl : closing r (t+1) = true)
    (ok : Counts r s) (lt : t < r.last) (m part : Marks) (hm : m.active.length ≤ s.center)
    (hp : part ∈ splitMarks m.active) (w : ℕ) (f : State → ℚ) :
    (w : ℚ) * binomial (s.center-m.active.length)
      (afterThin rankPrice r t (step rankPrice r (t+1) f) (masked s m) part) =
    eval r t s f (column r t s.center m part w) := by
  let g := reward rankPrice r t (step rankPrice r (t+1) f)
    (masked s m) (quietMarks (masked s m) part)
  let b := fun i => ((uniformMoves r t s i).map g).sum
  have e : afterThin rankPrice r t (step rankPrice r (t+1) f) (masked s m) part =
      fun j => b (j+part.active.length) := by
    funext j
    rw [maskThin _ _ _ _ _ _ _ _ _ rfl,if_neg (by simp [lt.ne])]
  have h := partLength hp
  rw [e,shift (k:=s.center) (by omega),mul_list_sum,List.map_map,eval]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
  dsimp only [Function.comp_def,b]
  rw [← mul_assoc,← Nat.cast_mul,mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  by_cases l : part.active.length ≤ i
  · exact move_eq op cl (uniform_fit ok lt le hv) m part l _ f
  have z : ∀ k j c, cost r t k j c m part 0 = zero := by
    intros
    simp [cost,fees,zero]
  simp only [Function.comp_def,evalMove,column,mult,l,false_and,if_false,mul_zero,
    Nat.cast_zero,zero_mul,z,linear_zero]

#print axioms column_eq
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
