import Alias29ColumnHot
namespace Short2755.Primary.RootGame.Alias29.External.Next
open _root_.Alias29.Digest
open CellChoice.Build.KeyTail ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
variable (v : Marks) (f : Failures)
instance (x : Answer) : Decidable (liveAt f x) := by unfold liveAt; dsimp only; infer_instance

def trial (g : Answer → ℚ) : ℕ → Wide.Cache → ℕ → ℚ
  | 0,_,_ => 0
  | _+1,_,0 => 0
  | n+1,s,k+1 => umean Answer fun x =>
      if (filterAt v (f.top \ s.1) s.2).pick x then
        if liveAt f x then g x else trial g n (repair f s x) k
      else trial g n s (k+1)

variable {f} (h : usable f)
theorem trial_eq (g : Answer → ℚ) (n : ℕ) (s : Wide.Cache) (k : ℕ) (ok : s.2 ⊆ f.suffix) :
    trial v f g n s k = Wide.scan h (target v) g n s k := by
  induction n generalizing s k with
  | zero => rw [trial,Wide.scan]
  | succ n ih =>
    cases k with
    | zero => rw [trial,Wide.scan]
    | succ k =>
      rw [trial,Wide.scan]
      apply congrArg (umean Answer)
      funext x
      simp only [wide v h s ok]
      cases e : (filterAt v (f.top \ s.1) s.2).pick x with
      | false =>
        simp only [Bool.false_eq_true,false_and,if_false,zero_add,skip v h s k x e]
        exact ih _ _ ok
      | true =>
        simp only [true_and,if_true]
        by_cases a : liveAt f x
        · simp only [a,if_true,add_zero]
        simp only [a,if_false,zero_add,pay v h s k x e a]
        exact ih _ _ (repair_sub s ok x)

theorem paid (g : Answer → ℚ) (n : ℕ) (s : Wide.Cache) (k : ℕ) (ok : s.2 ⊆ f.suffix) :
    trial v f g n s k =
    Wide.prob h (target v) n s k * Wide.accepted h (target v) g := by
  rw [trial_eq v h _ _ _ _ ok,Wide.conditional]
#print axioms paid
end
end Short2755.Primary.RootGame.Alias29.External.Next
