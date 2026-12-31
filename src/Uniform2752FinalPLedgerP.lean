import Alias29ExternalLedger
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
open Census _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
structure LedgerP {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
  (x : Load.TableLaw g) (y : Load.HighLaw c) (a d : ℚ) : Prop where
 pool : a+d ≤ 22400
 hd : d ≤ 3200
 mean : g.sumFee Load.linearFee ≤ 40000/10^6
 hc : c.pooledCost + 2/10^16 ≤ d/10^6
 nx : ∀ k n b, 0 ≤ x.score k n b
 ny : ∀ k n b, 0 ≤ y.score k n b
 localPrice : ∀ k n b, regular k n b ≤ x.score k n b + y.score k n b
end
end Short2755.Primary.RootGame.Alias29.External
