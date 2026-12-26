import Uniform2754TransportBottomDriverOuterDecoder
import Uniform2752FinalPPostedGame
import Uniform2754FinalPSetEvent
import Uniform2754FinalPSetOmit

/-!
Statement and proofs; built by the lead before landing.

Statement first. The P-line twin of `Physical.decoder`, `normal_decoder`, `rare_decoder` (Uniform2754TransportBottomDriverOuterDecoder, on main), for the scan input
`v : Wide.Scan2754P.Input P`: `Physical.decoderP P v f` is the screened number of the P draw check (`Draw2754P.check P (postedMasked P v f h).m v.t` when `strong f`, `Wide.Scan2754P.good P (Wide.data z) v.t`
when `usable f` and not strong, `none` otherwise), and
`normal_decoderP P v f (h : strong f) : 𝒮[accDist (config (Strong2754P.postedMasked P v f h).game)] = 𝒮[decodeLaw (decoderP P v f)]`,
`rare_decoderP P v f (h : ¬strong f) (z : usable f) : 𝒮[accDist (config (Wide.Scan2754P.game P (Wide.data z) v))] = 𝒮[decodeLaw (decoderP P v f)]`.
Adapted from `Uniform2754TransportBottomDriverOuterDecoder` (`decoder`, `normal_decoder`, `rare_decoder`); changes: `Draw2754.check`, `Wide.Scan2754.good`, `Wide.Scan2754.game`,
`postedMasked`, `Draw2754.exists_live`, `Wide.Scan2754.exists_live` become the `P` ones (`Draw2754P.exists_live P`, `Wide.Scan2754P.exists_live P`); `game_equiv` and `Projection.lawFor` are the landed generic lemmas.
Open inputs: none (definition and two lemmas from landed lemmas). Joint satisfiability: no hypotheses beyond `strong f`, `usable f`.
-/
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
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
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
