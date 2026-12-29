import Uniform2752ReaderShift
import Match_CodeWBase

/-! Rational joint exchange on the shared tape. The free set may
depend on the placement index. Each assignment is counted once,
without normalizing separately at each placement. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Panel
open Alias29.U2752.Coupled ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {Q P B : Type} [Fintype P] {q : ℕ} (h : 4 ≤ q)
    (N : P → Finset Q)
    (S : ∀ p, Tape 4 → Adaptive (A := BitVec 256) (N p) (q-4))
    (bg : P → Q → BitVec 256) (read : P → Tape 4 → (Q → BitVec 256) → B)

abbrev Assignments := Σ p, Cells (N p) → BitVec 256

def initialSample (d : Tape q) (z : Assignments N) : B :=
  read z.1 (firstFour h d) (fillFree (bg z.1) z.2)

def finalSample (d : Tape q) (z : Assignments N) : B :=
  read z.1 (firstFour h d)
    (destFull (S z.1 (firstFour h d)) (fillFree (bg z.1) z.2) (suffix d))

theorem sample_mean (f : B → ℚ) :
    umean (Tape q) (fun d => umean (Assignments N) (fun z =>
      f (finalSample h N S bg read d z))) =
    umean (Tape q) (fun d => umean (Assignments N) (fun z =>
      f (initialSample h N bg read d z))) := by
  unfold umean
  rw [← sum_div, ← sum_div, sum_comm, sum_comm (s := (univ : Finset (Tape q)))]
  apply congrArg (fun a : ℚ => a / (Fintype.card (Assignments N) : ℚ) / (Fintype.card (Tape q) : ℚ))
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  exact sum_congr rfl fun p _ => exchange_reader_sum h (S p) (bg p)
    (fun head x => f (read p head x))

theorem matched_mean (C : Tape q → Type) [∀ d, Fintype (C d)]
    (index : ∀ d, C d ≃ Assignments N)
    (x y : ∀ d, C d → B)
    (before : ∀ d c, x d c = initialSample h N bg read d (index d c))
    (after : ∀ d c, y d c = finalSample h N S bg read d (index d c))
    (f : B → ℚ) :
    umean (Tape q) (fun d => umean (C d) (fun c => f (y d c))) =
    umean (Tape q) (fun d => umean (C d) (fun c => f (x d c))) := by
  refine Eq.trans ?_ ((sample_mean h N S bg read f).trans ?_)
  · refine umean_congr fun d => ?_
    rw [← umean_equiv (index d) (fun z => f (finalSample h N S bg read d z))]
    exact umean_congr fun c => congrArg f (after d c)
  · refine umean_congr fun d => ?_
    rw [← umean_equiv (index d) (fun z => f (initialSample h N bg read d z))]
    exact umean_congr fun c => congrArg f (before d c).symm

end
end Uniform2754.Compiler.Tape.ReaderService.Panel
