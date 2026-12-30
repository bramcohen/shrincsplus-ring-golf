# Frame-five return to the caller

## Approach

Pass the conditional root witness to the caller. Separate the
selected-record and workspace obligations from the saved-word
equalities and return code.

## Estimate

No further steps or hash requests are required for this conversion.

## Proof

On a miss choose any mark. On a hit, take the witnessed accepting
state, use its selected record and workspace conditions to derive
Chosen, and compose the three saved-word equalities with the
conditions at the start of the frame-five batch.
