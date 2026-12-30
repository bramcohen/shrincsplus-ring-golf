# Handoff frame independent of the retry program at 2,752

## Approach

Separate the packed position, address sets and frame projection
from execution of the retry routine. The handoff only needs facts
about retained memory, which are common to both program layouts.

## Estimate

No instruction or hash charge changes. These statements relate
two states without running the retry helper.

## Proof

Use the packed coordinates to recover the physical log position.
The handoff retains both saved seeds, path, table, log, counters
and decoded words, including the 56 additional addresses in
SignLogCapPads2752.md. Project its frame to the retry addresses by
splitting on these classes. The packed position and both frame
definitions are unchanged from SignLogResumeFrame2752 and
SignLogRetryRoute2752.
