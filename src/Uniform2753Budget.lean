import Uniform2754ChainPhysicalInvoiceFactored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
noncomputable section
set_option maxHeartbeats 1700000

/-- Round up individual subtotals. The assumptions in Inputs still require proofs. -/
def quote2753 : Prices exactRows :=
  { factoredTargets with warm := 958608/1000, terminal := 114622011/10^6 }

def room2753 (p : Prices exactRows) (hi : ℚ) := 62378397285/10^7 - (p.total + hi)

theorem reserve2753 :
    584629566/10^6 ≤ room2753 quote2753 (1011982/1000) ∧
    room2753 quote2753 (1011982/1000) < 584629567/10^6 := by
  unfold room2753 quote2753 factoredTargets Prices.total Prices.targets
  norm_num

#print axioms reserve2753
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
