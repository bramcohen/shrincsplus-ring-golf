import Alias29PairRows
namespace ShrincsGolfCandidate.Match.Pair
def tab2 : List ℕ := ShrinkPairRows2752.law 2
def tab3 : List ℕ := ShrinkPairRows2752.law 3
def tab4 : List ℕ := ShrinkPairRows2752.law 4
def u45 : ℕ := ShrinkPairRows2752.inverse45
set_option maxRecDepth 100000 in
theorem tab_ok : check 46 80 (2 ^ 360 + 1) 57640 (2 ^ 57640) u45 [[], tab2, tab3, tab4] = true := by decide +kernel

#print axioms tab_ok
end ShrincsGolfCandidate.Match.Pair
