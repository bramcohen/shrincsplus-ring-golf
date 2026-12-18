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

/-- Any redistribution satisfying the pooled cap is acceptable. -/
theorem pay2753 {p : Prices exactRows} (h : Inputs p) {hi : ℚ}
    (deep : largeBill (during deepRate) ≤ hi / 10^6)
    (cap : hi ≤ 273258277/10^5) (room : 0 ≤ room2753 p hi) :
    Ledger2754.ClosedHigh.Screened p.total hi ∧ p.total + hi ≤ 62378397285/10^7 :=
  ⟨⟨Reentry.Uniform2754.PairedLow.verified,
    physicalLow p h.three h.complete h.incomplete h.late h.retained,deep⟩,sub_nonneg.mp room⟩

theorem target2753 (h : Inputs quote2753)
    (deep : largeBill (during deepRate) ≤ (1011982/1000) / 10^6) :
    Ledger2754.ClosedHigh.Screened quote2753.total (1011982/1000) ∧
      quote2753.total + 1011982/1000 ≤ 62378397285/10^7 :=
  pay2753 h deep (by norm_num) ((by norm_num : (0:ℚ) ≤ 584629566/10^6).trans reserve2753.1)
#print axioms reserve2753
#print axioms target2753
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
