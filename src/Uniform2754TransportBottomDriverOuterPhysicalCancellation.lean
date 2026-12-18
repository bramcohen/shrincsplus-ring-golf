import Uniform2754TransportBottomDriverOuterPhysicalReceipts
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

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

attribute [local irreducible] trial
variable {f : Failures} (h : usable f) (t : Carry)
theorem trial_flag (r : Salt) (u : Salt → Answer) :
    failAt h t r u = 0 ∨ failAt h t r u = 1 := by
  unfold failAt
  rcases trial_binary h t (fun i => u (r+i)) (2^26) (f.top,∅) 26 with v|v
  · exact Or.inr (by rw [v,sub_zero])
  exact Or.inl (by rw [v,sub_self])
theorem harmless (r : Salt) (u : Salt → Answer) : 0 ≤ failAt h t r u := by
  rcases trial_flag h t r u with k|k <;> rw [k] <;> decide
variable (δ : Dig) (r : Starts) (q : ℕ) (A : FibTab → Driver) (fib : FibTab) (H : DigTab)
theorem debit_ge : 0 ≤ debit δ r q h t A fib H :=
  sum_nonneg fun m _ => harmless h t (r m) (combined fib H m)
theorem clean (low : debit δ r q h t A fib H < 1) (m : Message) (seen : m ∈ visited δ r H q (A fib)) :
    trial h t (fun i => combined fib H m (r m+i)) (2^26) (f.top,∅) 26 = 1 := by
  have k : failAt h t (r m) (combined fib H m) < 1 :=
    lt_of_le_of_lt (single_le_sum (fun a _ => harmless h t (r a) (combined fib H a)) seen) low
  have z := (trial_flag h t _ _).resolve_right (ne_of_lt k)
  exact (sub_eq_zero.mp z).symm
#print axioms clean

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
