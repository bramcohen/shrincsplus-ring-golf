import Uniform2754TransportBottomDriverOuterPatch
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

open _root_.Uniform2754.Compiler.Tape (MiddleBlock)

theorem player_price (A : FibTab → Driver) (q : ℕ)
    (dec : BitVec 256 → Option Answer) (δ : Dig) (r : Starts) {f : Failures} (h : usable f) (t : Carry)
    (publicView : PublicPlayer A) :
    (expectedValue (SF dec) fun fib => expectedValue (ST dec) fun H =>
      ENNReal.ofReal (debit δ r q h t A fib H:ℝ)) ≤
      ENNReal.ofReal (((q:ℚ)*(1/2^272):ℚ):ℝ) := by
  obtain ⟨sz,D,c,p,v,pg,e⟩ := publicView
  rw [e]
  exact actual_price c p v pg dec δ r q h t
#print axioms player_price

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
