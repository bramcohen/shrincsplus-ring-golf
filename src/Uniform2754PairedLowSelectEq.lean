import Uniform2754PairedLowSelect
import Uniform2754PairedLowCarryEq
namespace Alias29.PairLite.Tape.P1
abbrev Program := ℕ → PickRow
def play (K : Program) (q D : ℕ) : ℕ → Rates
 | 0 => finish q
 | n+1 => directOrWide (K (10-n)) (step registered 16 (10-n) q D (play K q D n))
def slot (K : Program) (j : ℕ) (C : Columns) : Program :=
 fun b => if b=j then retained C else K b
def beginPlan : Program := fun _ _ _ _ _ => true
theorem extPlan {K J : Program} {m : ℕ} (h : ∀ j, 11-m≤j → K j=J j)
  (q D : ℕ) : play K q D m = play J q D m := by
 induction m with
 | zero => rfl
 | succ n ih => rw [play,play,h _ (by omega),ih (fun j hj => h j (by omega))]
theorem firstPlan (q D : ℕ) : memo (fastFinish q) = play beginPlan q D 0 := by
 rw [memoEq,fastFinishEq,play]
end Alias29.PairLite.Tape.P1
