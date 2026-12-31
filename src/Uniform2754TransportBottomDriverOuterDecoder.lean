import Uniform2754TransportBottomDriverModel
import Uniform2754FinalFixedRow
import Uniform2754FinalFixedCost
import Uniform2754FinalPostedCap
import Uniform2754FinalPoint
import Uniform2754FinalCap
import Uniform2754FinalForest
import Uniform2754Menu
import Uniform2754TransportBottomDriverVisible
import Uniform2754TransportBottomDriverJoinData
import Uniform2754TransportBottomDriverMiddleBlock
import Uniform2754TransportBottomDriverMiddlePoint
import Alias29ColumnClassify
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
open Wide.Scan2754 (Input event event_mono collect gathered)
open Final2754
open Projection _root_.Alias29.TableRun
namespace Physical
def decoder (v : Input) (f : Failures) :=
 if h : strong f then screened (Draw2754.check (postedMasked v f h).m v.t) ∘ numberOf
 else if z : usable f then screened (Wide.Scan2754.good (Wide.data z) v.t) ∘ numberOf
 else fun _ => none
theorem game_equiv (g : Game Answer) : accDist (config g) = drawIf g.acc g.dist := by
 unfold accDist drawIf
 simp only [map_eq_pure_bind]
 rfl
theorem normal_decoder (v : Input) (f : Failures) (h : strong f) :
  𝒮[accDist (config (postedMasked v f h).game)] = 𝒮[decodeLaw (decoder v f)] := by
 rw [decoder,dif_pos h,game_equiv]
 exact Projection.lawFor _ (Draw2754.exists_live (postedMasked v f h).m v.t)
theorem rare_decoder (v : Input) (f : Failures) (h : ¬strong f) (z : usable f) :
  𝒮[accDist (config (Wide.Scan2754.game (Wide.data z) v))] = 𝒮[decodeLaw (decoder v f)] := by
 rw [decoder,dif_neg h,dif_pos z,game_equiv]
 exact Projection.lawFor _ (Wide.Scan2754.exists_live (Wide.data z) v.t)
#print axioms normal_decoder
#print axioms rare_decoder
end Physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
