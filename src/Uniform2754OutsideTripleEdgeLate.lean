import Alias29ContactsOccurrence

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Contacts Batch
open scoped Classical
noncomputable section

def late : ℚ := ∑ j : Fin 44,
  if 32 ≤ j.val then smallBill (occurrenceCost (deepAt j.val)) else 0

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
noncomputable section

/-- The late edge in the scale of the budget. -/
def lateSum : ℚ := Edge.late * 10^6

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
