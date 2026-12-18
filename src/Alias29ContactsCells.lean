import Alias29ContactsMixCounts
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
noncomputable section

def firstCell (k r : ℕ) : ℚ :=
  if k < 4 ∧ r < 4 then firstCond k r else 1

def deduction (k r : ℕ) : ℚ :=
  if k=1 ∧ r=0 then (2320*1020-5640)/1020^3
  else if k=2 ∧ r=0 then 71034368512/1020^4
  else if k=1 ∧ r=1 then 129751688324/(6*1020^4)
  else 0

def secondCell (k r : ℕ) := firstCell k r - deduction k r
end
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
