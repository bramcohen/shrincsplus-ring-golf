import Alias29ContactsRanks
namespace Short2755.Primary.RootGame.Alias29.PhysicalRanks
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
def terminalHits (i j : Key) :=
  (if third j ≤ third i then 1 else 0)+(if second i=13 ∧ third j=0 then 1 else 0)
theorem terminalTotal : total (fun i => weight i * total (fun j =>
    weight j * terminalHits i j)) = 34070 := by decide +kernel
#print axioms terminalTotal
end Short2755.Primary.RootGame.Alias29.PhysicalRanks
