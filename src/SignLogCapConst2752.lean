/-! The two per-unit allowances of the capped lower search, kept apart
from the budget file so the frame view does not import the offer
supply. See docs/reduction/SignLogCapSearch2752.md, "Estimate". -/

namespace Alias29.U2752.SignerLog.Scan.Offers

/-- Per-record linear allowance of the search. -/
def linear : Nat := 300

/-- The resume from a retried offer back to the next offer. -/
def resumeCost : Nat := 35

end Alias29.U2752.SignerLog.Scan.Offers
