import RootFundShort
namespace Short2755.Primary.RootGame.CellChoice
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track Reserve
open Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert (cell)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000
open Wide
namespace Prefix
open PrefixMean



def slope := Primary.allowance * biasFactor * tier
theorem slopePos : 0 < slope := by decide +kernel

def ceiling (q : ℕ) := ((q:ℚ)*(1/2^127) - loaded q 0)/slope
theorem ceilingIff (q : ℕ) (p : ℚ) : p ≤ ceiling q ↔ loaded q p ≤ q*(1/2^127) := by
  rw [ceiling,le_div_iff₀ slopePos,le_sub_iff_add_le]
  rw [show p*slope + loaded q 0 = loaded q p by unfold slope loaded combined131; ring]

theorem ceilingPos (q : ℕ) (h : 100 ≤ q) : 0 ≤ ceiling q :=
  le_trans (by positivity) ((ceilingIff q _).mpr (Build.loadShort q h))

theorem loadCeiling (q : ℕ) : loaded q (ceiling q) = q*(1/2^127) := by
  have e : ceiling q * slope = q*(1/2^127)-loaded q 0 := div_mul_cancel₀ _ slopePos.ne'
  rw [←show ceiling q*slope + loaded q 0 = loaded q (ceiling q)
     by unfold slope loaded combined131; ring, e,sub_add_cancel]
#print axioms ceilingIff
#print axioms loadCeiling
end Prefix
end
end Short2755.Primary.RootGame.CellChoice
