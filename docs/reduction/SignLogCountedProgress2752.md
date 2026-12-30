# From the count return and paid visits to coverage at 2,752

## Approach

Use SignLogBootCover2752 for startup and the successful chain.
Use SignLogResumePath2752 on failures with positive remaining counters.
Both use the same saved tree projection and mark from the actual root.

## Estimate

After the count return, 3647 steps suffice to enter the live scan.
A failure prefix must reserve 45 steps for recording and resumption
within its paid budget. Room charges all scan and paid budgets as in
SignLogActualCover2752. No further steps arise from composing proofs.

## Proof

At an arbitrary paid entry the model supplies either success or a
specific failing stage. The local agreement handles success. In the
failure case obtain the prefix at this stage, then use the decoder
and walk witnesses retained by AtEntry to restore the saved invariant.
The resulting history has exactly this failure prepended. These two
implications and the query guard give counted_paths. Specialize to
each successful key root and use counted_gaveUp at the count return.
This proves ActualCover under local path and startup hypotheses.
The remaining probability hypothesis is the marked search certificate
for each key, message, mark and covering domain.
