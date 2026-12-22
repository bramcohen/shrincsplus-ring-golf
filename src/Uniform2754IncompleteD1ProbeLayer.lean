import Uniform2754IncompleteD1ProbeFit
import Uniform2754IncompleteD1MaskDot

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def probeMass (r : Row) (t k h : ℕ) (test : Check)
    (n : ℕ) (ms : ℕ → Marks) (mass : ℕ → ℕ) (i : ℕ) :=
  ∑ l ∈ range n, mass l * routeProbe r t k h test (ms l) i

def probeOut (r : Row) (t : ℕ) (f : State → ℚ) (s : State)
    (h n : ℕ) (ms : ℕ → Marks) (mass : ℕ → ℕ) (v : Move) :=
  ∑ i ∈ range 5, (probeMass r t s.center h v.check n ms mass i : ℚ) *
    probePay r (t+1) f ((target r t s {} v).reset r (t+1)) i

theorem probeOutEq {r : Row} {t : ℕ} (op : closing r t = false)
    (cl : closing r (t+1) = true) (f : State → ℚ) (s : State) (h j n : ℕ)
    (ms : ℕ → Marks) (mass : ℕ → ℕ) (v : Move) (mem : v ∈ uniformMoves r t s (j+h)) :
    (∑ l ∈ range n, (mass l : ℚ) *
      routedPay rankPrice r t (step rankPrice r (t+1) f) s h v (ms l)) =
      probeOut r t f s h n ms mass v := by
  have early : t ≠ r.last := by simp [closing] at op; exact op.2
  have eq (m : Marks) := routeProbeEq op cl f s h v m (probeFit early mem m)
  simp only [eq,mul_sum,probeOut,probeMass,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_assoc]
  rw [sum_comm]

theorem probeLayer {r : Row} {t : ℕ} (op : closing r t = false)
    (cl : closing r (t+1) = true) (f : State → ℚ) (source : State) (a n : ℕ)
    (ms : ℕ → Marks) (mass : ℕ → ℕ) (shape : ∀ l < n, (ms l).active.length = a) :
    let s := source.reset r t
    (∑ l ∈ range n, (mass l : ℚ) *
      step rankPrice r t (step rankPrice r (t+1) f) (masked source (ms l))) =
      ∑ h ∈ range (a+1), binomial (s.center-a) (fun j =>
        ((uniformMoves r t s (j+h)).map fun v =>
          (v.weight : ℚ) / 2^v.shift * probeOut r t f s h n ms mass v).sum) := by
  let s := source.reset r t
  have early : t ≠ r.last := by simp [closing] at op; exact op.2
  refine (maskDot _ _ _ _ _ _ _ _ _ shape).trans ?_
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro j _
  apply congrArg ((↑((s.center-a).choose j) : ℚ) * ·)
  have eq := maskBatch rankPrice r t (step rankPrice r (t+1) f) s h j n ms mass
    (probeOut r t f s h n ms mass) (fun v mem _ => probeOutEq op cl f s h j n ms mass v mem)
  simpa only [beq_eq_false_iff_ne.mpr early,Bool.false_and,Bool.false_eq_true,if_false] using eq

#print axioms probeLayer
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
