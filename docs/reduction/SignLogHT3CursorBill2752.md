# Cost of a partner scan with a saved cursor

## Approach

Compute the next reserve from the two halves of the word written
by the partner scan. The low half contains STEP and the high
half contains CUR. The write leaves both child starts intact.

## Estimate

An exhausted scan costs four per skipped record plus five.
A match at offset i costs 4i + 9 and saves the address of the
next record. The scan charge together with the new reserve fits
6,000 plus the initial shortfall divided by eight.

## Proof

On exhaustion the high half is zero, so the new reserve is zero
regardless of STEP. On a match the low half is unchanged. The
selected start therefore remains the same and the saved pointer
has advanced by 32(i + 1) bytes. Apply the two arithmetic bounds
from SignLogHT3Cursor2752.
