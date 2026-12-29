# Three caller words through the HT3 suffix

## Approach

Track both halves of the seed and the log word through each batch,
row and request. Use pointwise equality of 64-bit memory words.

## Estimate

All three words lie below 0x58208, outside the hash packet. The
first writable header starts above this interval, as do the records.

## Proof

For a batch apply unchanged to both aligned halves and reassemble
the word by division with remainder. For a row the unique write is
to the cursor word. For an insertion use the preserved region before
the first slot. The root return preserves memory.
