# Keeping the failure log during a lower path handoff

## Approach

Start with the existing frame on the selected records and path
table. Extend it by the 27 log addresses, treating the count
word just like the 26 entries.

## Estimate

Log words occupy addresses from 0x58200 through 0x582d0. This
is below every mark base and strip write, and separate from
the carry, nonce and cursor slots. The extension is exact.

## Proof

Classify a protected address as an ordinary route word, seed,
packer word or log word. For the seed use the low frame. For the
packer use the exclusions and path frames in SignLogCapPads2752.md. The ordinary case uses the saved path frame. For a
log word, use the handoff's unchanged predicate, with bounds on
its natural address to exclude each exceptional slot. The same
argument also covers HT3 before the first lower call.
