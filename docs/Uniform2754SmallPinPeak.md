# One counter for simultaneous contributions

For a fixed set of earlier positions, the quantity to bound is the product of 1 + bᵢmᵢ. Here bᵢ is a nonnegative slope and mᵢ counts later endpoints that affect position i. The proof is conditional on the affine price bound for each earlier position.

## Exact table

For a threshold z ≥ 1 the sequence (1 + bᵢr)/zʳ increases up to a peak and then decreases. The adjacent inequalities on either side of a proposed peak suffice even when the maximum is tied. Peak.largest verifies this. Multiplying the individual maximum values and zᵏ bounds every allocation of at most k increments. If the proposed peaks total k the bound is attained.

The generator finds thresholds by sorting the ratios of successive linear values. Lean checks each witness using rational arithmetic. The sorting code can therefore be replaced without changing the proof. SmallPinPeakPilot.py reproduces SmallPinPeakPilot.lean with q=20, orientation A, positions 1 through 9, age 10, using the supplied nine slopes. PeakPilot checks all nine stored values for counts zero through eight and both overflow ratios. The slopes still need their own justification.

## Continuing past the table

The counter saturates at the last stored index. A step causing one excess increment multiplies by x. Two excess increments multiply by xy. The peak witness at index cap + 1 bounds all additional increments by y, where 1 ≤ y ≤ x. Restarting at x on the next step is conservative. Envelope.walk proves the whole list inequality. Envelope.atMostTwo shows that an endpoint can affect at most two earlier positions at distances 10 and 11.

For a marker at time at most 35 and depth below nine the endpoint is at most 44. This excludes the exceptional endpoint at 45. The later-time calculation still needs its separate rule. Count only distinct earlier positions. Repeated later endpoints are preserved in the list.

## Remaining checks

Supply the actual slopes and active positions for every applicable row. Verify the physical price comparison including activations before taking products. Certify the resulting recursive price table and the remaining tail cases. No saving from this experiment has been entered in the combined forecast.

Meter.paidCredit checks the relationship to the physical list of markers through time 35. Meter.sheet factors out the accumulated overflow payment before each step. Meter.masked needs numerical entries indexed by the remaining label set, counter, jump, anchor and debit. The selected position tests and the cheaper price for eligible labels are available here. Census.combined reuses those rows by label count. The group price needs to dominate every label it represents. Census.initialRight accounts for removal of the first right label and its counter increment. SiteData.screenRight rejects an early scheduled return below 1536 and applies the terminal test to eligible off-center labels. screenedInvoice consumes that estimate on the ordinary branch.
