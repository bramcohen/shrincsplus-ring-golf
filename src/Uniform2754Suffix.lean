import Uniform2754Flags
import Alias29AdjustedTree
namespace Alias29.Integer.Recover
set_option maxHeartbeats 3000000
theorem lastThree (u q d : ℕ) (h : d ≤ 3) : phase u q d = Integer.phase u q d := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [phase, Integer.phase, ih _ (by omega)]
    simp only [fastAt, Integer.fastAt, fastStep, Integer.fastStep, groupDebt,
      Integer.groupDebt, max_eq_right (show 8 ≤ 10-d by omega)]
theorem shared (u v q d : ℕ) (hd : d ≤ 9) : phase u q d = phase v q d := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [phase,phase]
    simp only [firstWidth,if_neg (show ¬10-d≤1 by omega),if_neg (show ¬11-d≤1 by omega)]
-- Retain old checked keys and compute any extra states by the original recurrence.
theorem reuse {u q d : ℕ} (hd : d ≤ 3) (T : Tree) (f : ℕ → ℕ)
    (eq : f = Integer.phase u q d) (ok : T.test f = true) :
    T.read f = phase u q d := (cached _ _ _ ok eq).trans (lastThree _ _ _ hd).symm
#print axioms reuse
end Alias29.Integer.Recover
