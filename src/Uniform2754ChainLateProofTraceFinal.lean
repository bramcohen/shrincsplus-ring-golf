import Uniform2754ChainLateProofTraceAdmission
import Uniform2754ChainLateProofTraceCounted

/-! End-of-run admission read directly from the count register and the
trace of reached dates. The final date cannot add a fresh direct lane. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}

def traceFlag (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j) (l : ℕ) :=
  ∃ i t, l < t ∧ t ≤ l+4 ∧ seen z i t ∧ 1 < rawFactor k x (y i) j t

theorem flag_encode {l : ℕ} (hi : l+4 ≤ j+1) :
    traceFlag k x y (encode k x y a) l ↔ flagged k x y a l := by
  constructor
  · rintro ⟨i,t,lo,u,h,e⟩
    exact ⟨i,t,lo,u,(seen_encode k x y a i t (u.trans hi)).mp h,e⟩
  · rintro ⟨i,t,lo,u,h,e⟩
    exact ⟨i,t,lo,u,(seen_encode k x y a i t (u.trans hi)).mpr h,e⟩

def finalTest (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j) (count : ℕ)
    (p : Profile) :=
  let b := j-j%4
  let f := fun l => mark (traceFlag k x y z l)
  admits j count (mark (0 < (historySet z b (j+1)).card))
    (f (b-4)) (f (b-8)) (f (b-12)) p

theorem final_test (long : 12 ≤ j) {p : Profile} {s : Finset (Fin n)} {z : Trace n j}
    (h : realizes k x y p z s) :
    finalTest k x y z (historySet z (resetDate j) (j+1)).card p := by
  obtain ⟨a,plan,e⟩ := h.2.2
  unfold finalTest
  dsimp only
  rw [history_period h,history_period h,←h.2.1]
  have eq (l : ℕ) (hl : l+4 ≤ j+1) : mark (traceFlag k x y z l) = mark (flagged k x y a l) := by
    rw [←e]
    simp only [mark,flag_encode hl]
  rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  exact terminal_flags long plan h.1

theorem counted_test (long : 12 ≤ j) {p : Profile} {s : Finset (Fin n)}
    (plan : admissibleStops k x y a r) (h : realizes k x y p (encode k x y a) s) :
    finalTest k x y (encode k x y a) (counted k x y a (resetDate j) j).card p := by
  rw [counted_last plan (by unfold resetDate; omega)]
  exact final_test long h

#print axioms counted_test
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
