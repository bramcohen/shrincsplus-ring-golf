import Uniform2754TransportBottomDriverOuterPhysicalReady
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

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Network Family feeMean)
open Physical
variable {Q : ℕ} (p : E → Basis) (f : Failures) (v : E → Dispatch Q)
def plan (e : E × FibTab) := plugged (v e.1) e.2
variable (a : ∀ e r H, (plan v e).Inputs ((p e.1).scene f).game r H)
def book : Family (E × FibTab) Q where
  x e := (plan v e).applyAt
  game e := ((p e.1).scene f).game
  ans e := ((p e.1).scene f).dist
  same e := ((p e.1).scene f).law
  quiet e := ((p e.1).scene f).quiet
  trial e r H := (plan v e).trial _ r H ((plan v e).recordOf _ r H (a e r H))
  trigger e U r H L perm d := Network.tagged ((plan v e).applyAt U) Q _ r H U d L perm

def outerLaw := fibLaw ξ (encoded (f:=f) p)
def budgetFees (i : InputAt (E × FibTab)) := (a i.1 i.2.1 i.2.2).fee
def winsAt (i : InputAt (E × FibTab)) := (plan v i.1).reward (a i.1 i.2.1 i.2.2).sk (a i.1 i.2.1 i.2.2).oracle
theorem expected_charge :
    (book p f v a).audit.amount (outerLaw ξ p f) =
      billed ξ (encoded (f:=f) p) (originalScenes (f:=f) p) (winsAt p f v a) := rfl
theorem expected_fee :
    (book p f v a).audit.fee (outerLaw ξ p f) =
      billed ξ (encoded (f:=f) p) (originalScenes (f:=f) p) (fun i => feeMean Q (budgetFees p f v a i)) := rfl
#print axioms expected_fee
#print axioms expected_charge

end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
