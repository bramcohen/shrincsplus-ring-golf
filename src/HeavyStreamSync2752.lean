import HeavyStreamResume2752
import HeavySharedRun2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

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


#print axioms same_step
#print axioms same_run
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
