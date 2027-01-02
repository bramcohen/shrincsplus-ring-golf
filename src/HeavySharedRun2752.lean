import HeavySharedEdges2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Shared

theorem same_growth {r s : Row} {t : ℕ} (h : Sync r s t) : growth r t = growth s t := by
  simp only [growth,h.lt.1.ne,h.lt.2.ne,if_false,perSlot,directRate,pairRate,pt,h.width,h.lanes]

theorem same_run {r s : Row} {T : ℕ} (cut : ℕ) (width : r.width = s.width)
    (lanes : r.lanes = s.lanes) (a : T+8 ≤ r.last) (b : T+8 ≤ s.last)
    (window : (T ≤ r.start ∧ T ≤ s.start) ∨
      (r.start = s.start ∧ r.block = s.block ∧ r.grouped = s.grouped)) :
    run r cut T = run s cut T := by
  have go (t : ℕ) (ht : t ≤ T) : run r cut t = run s cut t := by
    induction t with
    | zero => simp only [run,initial,width,lanes]
    | succ t ih =>
      have h : Sync r s t := ⟨width,lanes,by omega,by omega,
        window.imp (fun w => ⟨lt_of_lt_of_le ht w.1,lt_of_lt_of_le ht w.2⟩) id⟩
      simp only [run,ih (by omega),h.sameAdvance,same_growth h,lanes]
  exact go T le_rfl

abbrev Snapshot := Layer × ℚ

def resume (r : Row) (cut T : ℕ) (a : Snapshot) : ℕ → Snapshot
  | 0 => a
  | d+1 =>
    let t := T+d
    let b := resume r cut T a d
    let x := b.2 + value pendingWeight (dropLayer cut b.1)
    (advance r t (keepLayer cut b.1),
      if x = 0 then 0 else (⌈growth r t * x⌉ : ℤ) + (roundingAllowance r.lanes : ℚ))

theorem resume_eq (r : Row) (cut T d : ℕ) {a : Snapshot} (h : a = run r cut T) :
    resume r cut T a d = run r cut (T+d) := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Nat.add_succ,run,resume]
    simp only [ih]

#print axioms same_growth
#print axioms same_run
#print axioms resume_eq
end ClosePool.Shared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
