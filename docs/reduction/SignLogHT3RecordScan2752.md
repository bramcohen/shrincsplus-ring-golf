# Record facts on leaving a pending row

## Approach

Split the scan on its exhausted and found constructors. Keep
both the live state and a conditional certificate for the two
registers at the request instruction.

## Estimate

Advancement clears CUR. On a match after n comparisons the next
pointer advances by 32(n+1) from its initial grid point. The
existing fit condition rules out truncation at 32 bits.

## Proof

The range and scan setup preserve memory. Transport the selected
list memberships through the cursor write. The saved STEP is
unchanged on a match, so the next cursor uses the same partner
start. On exhaustion the resume PC excludes a pending request.
The cursor arithmetic follows SignLogHT3CursorBill2752.
