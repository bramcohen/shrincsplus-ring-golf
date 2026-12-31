import RootFundCore
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount observe goodDigest Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
theorem loadShort (q : ℕ) (h : 100 ≤ q) :
  Prefix.loaded q (q*(99/100/2^127)) ≤ q*(1/2^127) := by
 let r := Primary.allowance * (biasFactor * (tier*(99/100/2^127) + half131))
 have pos : 0 ≤ 1/2^127-r := by decide +kernel
 have cost : Prefix.loaded 100 (100*(99/100/2^127)) ≤ 100*(1/2^127) := by decide +kernel
 have t : (100:ℚ) ≤ q := by exact_mod_cast h
 have e := mul_nonneg (sub_nonneg.mpr t) pos
 unfold Prefix.loaded combined131 at cost ⊢
 dsimp only [r] at e
 push_cast at cost
 linarith only [cost,e]
#print axioms loadShort
end
end Short2755.Primary.RootGame.CellChoice.Build
