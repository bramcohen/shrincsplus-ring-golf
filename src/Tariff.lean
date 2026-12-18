import BillRoll
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll

def aliases (seven : Bool) : ℚ := if seven then 7 else 8

def aliasUnit (seven : Bool) (j : ℕ) : ℚ :=
  if j<7 then 0 else if j=7 then recent 13 seven else
    if j<14 then 1/2 else 1/4

theorem tariff (j : ℕ) (hj : 7≤j) (δ : ℤ) (a : ℚ) (ha : 1≤a)
    (double : j=7 → ¬(δ=1 ∨ δ= -1) → a=2) :
    Joint.fee j δ ≤ a * (aliases false * aliasUnit false j /1024) := by
  unfold Joint.fee aliases aliasUnit recent
  by_cases k : j=7 ∧ ¬(δ=1 ∨ δ= -1)
  · rw [double k.1 k.2,k.1]; norm_num [k.2]
  · simp only [if_neg (show ¬j<7 by omega),if_neg k,Bool.false_eq_true]
    split_ifs <;> first | contradiction | omega | norm_num <;> linarith only [ha]


#print axioms tariff
end
end Short2755.Primary.Trio.Track
