import Uniform2754FinalStrong
import Uniform2754FinalPEvent
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct

structure Spec (P : _root_.Alias29.U2754.DigestP.Point) extends Wide.Scan2754P.Input P where
  m : Mask (Fin 512)
def Spec.key {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) : Key :=
  ⟨u.m,fun _ _ _ _ _ => 0,u.oth,u.other⟩
def Spec.game {P : _root_.Alias29.U2754.DigestP.Point} (u : Spec P) : Game Answer :=
  ⟨Draw2754P.pass P u.m u.t,Draw2754P.dist P u.m u.t,u.oth,Wide.Scan2754P.event P,
    Wide.Scan2754P.event_mono P,u.other⟩
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
-- probe mintest 1231
