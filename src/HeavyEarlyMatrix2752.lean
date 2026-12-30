import HeavyEarlyColumn2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open LoadFamily
variable {r : Row} {t : ℕ} {s : State}

def combine {A : Type} (xs : List A) (p : A → Matrix) : Matrix :=
  fun i c j => collect xs (fun x => p x i c j)

theorem eval_combine {A : Type} (r : Row) (t : ℕ) (s : State) (f : State → ℚ)
    (xs : List A) (p : A → Matrix) :
    eval r t s f (combine xs p) = (xs.map fun x => eval r t s f (p x)).sum := by
  unfold eval
  rw [exchangeLists xs (List.range (s.center+1))
    (fun x i => ((uniformMoves r t s i).map (evalMove r t s f (p x) i)).sum)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [exchangeLists xs (uniformMoves r t s i) (fun x => evalMove r t s f (p x) i)]
  simp only [evalMove,combine,linear_collect,mul_list_sum,List.map_map,Function.comp_def]

def matrix (r : Row) (t k : ℕ) (m : Marks) (w : ℕ) : Matrix :=
  combine (splitMarks m.active) (fun part => column r t k m part w)

theorem matrix_eq (op : closing r t = false) (cl : closing r (t+1) = true)
    (ok : Counts r s) (lt : t < r.last) (x : State) (m : Marks)
    (e : x.reset r t = masked s m) (hm : m.active.length ≤ s.center)
    (w : ℕ) (f : State → ℚ) :
    (w : ℚ) * step rankPrice r t (step rankPrice r (t+1) f) x =
      eval r t s f (matrix r t s.center m w) := by
  rw [step_nested _ _ _ _ _ x e,matrix,eval_combine]
  dsimp only
  rw [mul_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro part hp
  have h := column_eq op cl ok lt m part hm hp w f
  rw [← listBinomial] at h
  exact h

#print axioms eval_combine
#print axioms matrix_eq
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
