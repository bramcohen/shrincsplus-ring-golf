import HeavyStreamPair2752
import HeavySharedRun2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace ClosePool.Stream

set_option maxHeartbeats 1300000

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

theorem same_step {r s : Row} {t : ℕ} (h : Shared.Sync r s t) (cut : ℕ) (a : Snapshot) :
    tick r cut t a = tick s cut t a := by
  simp only [tick,advance,h.close,finish,grouped,h.sameParcel,h.sameOutput,
    frontier,h.edgeList,grow,Shared.same_growth h,h.lanes]

theorem same_run {r s : Row} {T : ℕ} (cut : ℕ) (width : r.width = s.width)
    (lanes : r.lanes = s.lanes) (a : T+8 ≤ r.last) (b : T+8 ≤ s.last)
    (window : (T ≤ r.start ∧ T ≤ s.start) ∨
      (r.start = s.start ∧ r.block = s.block ∧ r.grouped = s.grouped)) :
    run r cut T = run s cut T := by
  have go (t : ℕ) (ht : t ≤ T) : run r cut t = run s cut t := by
    induction t with
    | zero => simp only [run,initial,width,lanes]
    | succ t ih =>
      have h : Shared.Sync r s t := ⟨width,lanes,by omega,by omega,
        window.imp (fun w => ⟨lt_of_lt_of_le ht w.1,lt_of_lt_of_le ht w.2⟩) id⟩
      rw [run,run s,ih (by omega),same_step h]
  exact go T le_rfl

end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
