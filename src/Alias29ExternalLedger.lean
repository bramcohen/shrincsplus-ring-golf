import Alias29ExternalWideScan
import Alias29ExternalRefined
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
structure Ledger {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
  (x : Load.TableLaw g) (y : Load.HighLaw c) (a d : ℚ) : Prop where
 pool : a+d ≤ 22400
 hd : d ≤ 3200
 mean : g.sumFee Load.linearFee ≤ 40000/10^6
 reg : g.sumFee Load.directFee + reserve ≤ a/10^6
 hc : c.pooledCost + 2/10^16 ≤ d/10^6
 nx : ∀ k n b, 0 ≤ x.score k n b
 ny : ∀ k n b, 0 ≤ y.score k n b
 localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
 {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
 (u : Key) (adv : Adv Salt Msg Answer) (q n : ℕ)
include L in
include L in
include L in
end
end Short2755.Primary.RootGame.Alias29.External
