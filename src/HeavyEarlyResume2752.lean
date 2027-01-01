import HeavyEarlySync2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Early

open Stream (Snapshot tick)

theorem same_run {r s : Row} {T : ℕ} (cut : ℕ) (width : r.width = s.width)
    (lanes : r.lanes = s.lanes) (a : T+8 ≤ r.last) (b : T+8 ≤ s.last)
    (window : (T ≤ r.start ∧ T ≤ s.start) ∨
      (r.start = s.start ∧ r.block = s.block ∧ r.grouped = s.grouped)) :
    run r cut T = run s cut T := by
  have sync (t : ℕ) (ht : t < T) : Shared.Sync r s t :=
    ⟨width,lanes,by omega,by omega,
      window.imp (fun w => ⟨ht.trans_le w.1,ht.trans_le w.2⟩) id⟩
  have go (d : ℕ) (hd : d ≤ T) : run r cut d = run s cut d := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      match d with
      | 0 => simp only [run,initial,width,lanes]
      | 1 =>
        rw [run,run s,Stream.same_step (sync 0 hd)]
        simp only [initial,width,lanes]
      | t+2 =>
        have h := sync t (by omega)
        have g := sync (t+1) (by omega)
        rw [run,run s]
        simp only [h.lt.1,h.lt.2,and_true,ih t (by omega) (by omega),
          ih (t+1) (by omega) (by omega),same_pair h g,Stream.same_step g]
  exact go T le_rfl

def resume (r : Row) (cut T : ℕ) (a : Snapshot) : ℕ → Snapshot
  | 0 => a
  | 1 => tick r cut T a
  | d+2 =>
    if (T+d)%4 = 2 ∧ T+d < r.last then
      pair r cut (T+d) (resume r cut T a d)
    else tick r cut (T+d+1) (resume r cut T a (d+1))

theorem resume_eq (r : Row) (cut T d : ℕ) {a : Snapshot} (h : a = run r cut T)
    (phase : T%4 ≠ 3) :
    resume r cut T a d = run r cut (T+d) := by
  subst a
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => rfl
    | 1 =>
      cases T with
      | zero => rfl
      | succ t =>
        have e : ¬ (t%4 = 2 ∧ t < r.last) := by omega
        rw [resume,show t.succ + 1 = t+2 from rfl,run r cut (t+2),if_neg e]
    | d+2 =>
      rw [resume,show T+(d+2) = T+d+2 from rfl,run r cut (T+d+2),
        ih d (by omega),ih (d+1) (by omega)]

#print axioms same_run
#print axioms resume_eq
end ClosePool.Early
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
