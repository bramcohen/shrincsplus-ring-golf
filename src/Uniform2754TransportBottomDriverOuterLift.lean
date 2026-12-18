import Uniform2754TransportBottomDriverOuterRawLaw
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
variable {sz : Sizes} {D : Type}

theorem nn {f : Failures} (h : usable f) (t : Carry) (r : Starts)
    (seen : Rows → Finset Message) (g : Rows) : 0 ≤ retryLoss h t r seen g := by
  apply sum_nonneg
  intro m _
  unfold failAt
  apply sub_nonneg.mpr
  rcases trial_binary h t (fun i => g m (r m + i)) (2^26) (f.top,∅) 26 with a|a
  · exact a.le.trans zero_le_one
  exact a.le

variable (dec : BitVec 256 → Option Answer) (δ : Dig) (r : Starts) (q : ℕ)
def rawH (g : Rows) : DigTab := fun j => dec (BitVec.ofFin (g j.2 j.1))
def fill (g : Rows) : FibTab := fun j => BitVec.ofFin (g j.1.2 j.1.1)
theorem decoded {fib : FibTab} {H : DigTab} (hf : fib ∈ support (SF dec)) (ht : H ∈ support (ST dec)) :
    rawH dec (combined fib H) = H := by
  funext j
  exact dec_fib dec hf ht j.1 j.2
def observed (A : FibTab → Driver) (g : Rows) :=
  visited δ r (rawH dec g) q (A (fill g))
variable {f : Failures} (h : usable f) (t : Carry)
def debit (A : FibTab → Driver) (fib : FibTab) (H : DigTab) : ℚ :=
  ∑ m ∈ visited δ r H q (A fib), failAt h t (r m) (combined fib H m)
theorem lift_price (A : FibTab → Driver)
    (fixed : ∀ g m v, m ∈ observed dec δ r q A (Function.update g m v) ↔ m ∈ observed dec δ r q A g)
    (same : ∀ fib H, visited δ r H q (A fib) = visited δ r H q (A (fill (combined fib H)))) :
    (expectedValue (SF dec) fun fib => expectedValue (ST dec) fun H =>
      ENNReal.ofReal (debit δ r q h t A fib H:ℝ)) ≤ ENNReal.ofReal (((q:ℚ)*(1/2^272):ℚ):ℝ) := by
  let seen := observed dec δ r q A
  have price := predictable h t r q seen fixed (fun _ => length _ _ _ _ _)
  have bound := (raw_ev dec (retryLoss h t r seen) (nn h t r seen)).le.trans
    (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr price))
  refine le_trans ?_ bound
  simp only [joined,expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono_of_support
  intro fib hf
  apply expectedValue_mono_of_support
  intro H ht
  unfold debit retryLoss seen observed
  rw [decoded dec hf ht,same fib H]
#print axioms lift_price

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
