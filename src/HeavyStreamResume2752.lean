import HeavyStreamPair2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

def resume (r : Row) (cut T : ℕ) (a : Snapshot) : ℕ → Snapshot
  | 0 => a
  | 1 => tick r cut T a
  | d+2 =>
    if (T+d)%4 = 2 ∧ T+d < r.last then
      pair r (T+d) cut (resume r cut T a d)
    else tick r cut (T+d+1) (resume r cut T a (d+1))

theorem resume_eq (r : Row) (cut T d : ℕ) {a : Snapshot} (h : a = run r cut T) :
    resume r cut T a d = run r cut (T+d) := by
  subst a
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => rfl
    | 1 => rfl
    | d+2 =>
      rw [resume]
      split
      · rename_i e
        rw [pair_eq _ _ _ _ e.1 e.2,ih d (by omega)]
        rfl
      rw [ih (d+1) (by omega)]
      rfl

#print axioms resume_eq
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
