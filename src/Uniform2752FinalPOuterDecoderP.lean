import Uniform2754TransportBottomDriverOuterDecoder
import Uniform2752FinalPPostedGame
import Uniform2754FinalPSetEvent
import Uniform2754FinalPSetOmit
set_option autoImplicit false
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
def decoderP (P : _root_.Alias29.U2754.DigestP.Point) (v : Wide.Scan2754P.Input P) (f : Failures) :=
 if h : strong f then screened (Draw2754P.check P (Strong2754P.postedMasked P v f h).m v.t) ∘ numberOf
 else if z : usable f then screened (Wide.Scan2754P.good P (Wide.data z) v.t) ∘ numberOf
 else fun _ => none
theorem normal_decoderP (P : _root_.Alias29.U2754.DigestP.Point) (v : Wide.Scan2754P.Input P)
  (f : Failures) (h : strong f) :
  𝒮[accDist (config (Strong2754P.postedMasked P v f h).game)] = 𝒮[decodeLaw (decoderP P v f)] := by
 rw [decoderP,dif_pos h,game_equiv]
 exact Projection.lawFor _ (Draw2754P.exists_live P (Strong2754P.postedMasked P v f h).m v.t)
theorem rare_decoderP (P : _root_.Alias29.U2754.DigestP.Point) (v : Wide.Scan2754P.Input P)
  (f : Failures) (h : ¬strong f) (z : usable f) :
  𝒮[accDist (config (Wide.Scan2754P.game P (Wide.data z) v))] = 𝒮[decodeLaw (decoderP P v f)] := by
 rw [decoderP,dif_neg h,dif_pos z,game_equiv]
 exact Projection.lawFor _ (Wide.Scan2754P.exists_live P (Wide.data z) v.t)
#print axioms normal_decoderP
#print axioms rare_decoderP
end Physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
