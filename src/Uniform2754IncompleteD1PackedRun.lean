import Uniform2754IncompleteD1PackedDate
import Uniform2754IncompleteD1MassPass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def runPhase (r : Row) (n : ℕ) :=
  if n = 0 then 0 else (r.last+1-n)%4

theorem nextPhase (r : Row) {n : ℕ} (len : n ≤ r.last) :
    paidPhase r (r.last-n) = runPhase r n := by
  unfold paidPhase runPhase closing
  simp only [Bool.or_eq_true,beq_iff_eq]
  split_ifs <;> omega

def runRows (r : Row) (w : ℕ) : ℕ → List PackedRow → List PackedRow
  | 0, xs => xs
  | n+1, xs => runRows r w n (dateRows r (r.last-n) w xs)

def runReady (r : Row) (w b : ℕ) : ℕ → List PackedRow → Bool
  | 0, _ => true
  | n+1, xs => dateReady r (r.last-n) w b xs &&
      runReady r w b n (dateRows r (r.last-n) w xs)

theorem runRowsLe {r : Row} {w b n : ℕ} {xs : List PackedRow} (z : ℕ × ℕ)
    (len : n ≤ r.last+1) (ok : runReady r w b n xs = true) :
    dateValue (runPhase r n) w (unrestricted rankPrice r z n) xs ≤
      dateValue 0 w (payout z) (runRows r w n xs) := by
  induction n generalizing xs with
  | zero => exact le_rfl
  | succ n ih =>
    rw [runReady,Bool.and_eq_true] at ok
    have eq : runPhase r (n+1) = (r.last-n)%4 := by
      simp only [runPhase,Nat.succ_ne_zero,if_false]
      omega
    rw [eq,unrestricted,runRows]
    refine (dateRowsLe ok.1 _ (MassPass.nn rankPrice r z n)).trans ?_
    rw [nextPhase _ (by omega)]
    exact ih (by omega) ok.2

#print axioms runRowsLe
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
