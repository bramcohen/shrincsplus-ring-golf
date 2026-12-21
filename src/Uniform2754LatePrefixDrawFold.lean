import Uniform2754LatePrefixDraw

/-! Once a survivor set is fixed, expose the target bit and the
pending helpers before choosing any fresh lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

variable (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
  (m : Marks) (i : ℕ) (a : Bool)

theorem draw_budget :
    ((draws s.pending).map fun b => b.weight s.pending (rebate r t s) a *
      budget r t s i (b.mode s.pending a) (resume price r t f s m)).sum =
    (2:ℚ)^s.center * ((List.range (if s.pending then 3 else 1)).map fun mode =>
      ((moves r t s i 1 mode).map (reward price r t f s m)).sum).sum := by
  have eq (mode : ℕ) : scaleMode r t s mode = modeWeight s.pending (rebate r t s) mode := by
    cases e : s.pending <;> simp [scaleMode,modeWeight,e]
  have h := draw_sum s.pending (rebate r t s) a
    (fun mode => budget r t s i mode (resume price r t f s m))
  rw [h,mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro mode _
  rw [Function.comp_apply,←eq]
  exact (moves_sum s price r t f m i mode).symm

def legalDraws (r : Row) (t : ℕ) (s : State) (i : ℕ) :=
  if t == r.last && i != s.center then [] else draws s.pending

theorem draw_fold (split : Marks) (d : ℕ) (size : d + split.active.length = i) :
    let all := {split with retired := split.retired ++ s.marks.retired}
    ((legalDraws r t s i).map fun b => b.weight s.pending (rebate r t s) a *
      budget r t s i (b.mode s.pending a) (resume price r t f s all)).sum =
    (2:ℚ)^s.center * afterThin price r t f s split d := by
  unfold afterThin legalDraws
  dsimp only
  rw [size]
  split
  · simp
  · exact draw_budget _ _ _ _ _ _ _ _

#print axioms draw_fold
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
