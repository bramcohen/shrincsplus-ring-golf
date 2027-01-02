import Alias29ColumnReply
import Uniform2754TransportBottomDriverOuterFrames
import Uniform2754TransportBottomDriverOuterRead
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 80000
set_option maxRecDepth 750
set_option exponentiation.threshold 550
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

open _root_.Alias29.Contest ShrincsGolf
attribute [local irreducible] frame msg frames



section
def mapRows {D : Type} (a : Message × Salt ≃ D) : (D → BitVec 256) ≃ Rows :=
  (Equiv.arrowCongr a.symm BitVec.equivFin.toEquiv).trans (Equiv.curry Message Salt Answer)
def readWith (D : Finset Query) (a : Message × Salt ≃ ↥D) (g : Hash) : Rows :=
  fun m r => (g (a (m,r)).val).toFin
theorem raw_read (D : Finset Query) (a : Message × Salt ≃ ↥D) (x : ↥D → BitVec 256) :
    readWith D a (extend D ∅ x) = mapRows a x := by
  funext m r
  have step : mapRows a x m r = (x (a (m,r))).toFin := rfl
  rw [step,readWith,value]
end

theorem combined_read (D : Finset Query) (a : Message × Salt ≃ ↥D)
    (e : ∀ m r, frame (a (m,r)).val = some (r,m)) (g : Hash) (fib : FibTab) (H : DigTab) :
    readWith D a (mergeH g fib H) = combined fib H := by
  funext m r
  rw [readWith,combined,rawReply g fib H (a (m,r)).val (e m r)]
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
