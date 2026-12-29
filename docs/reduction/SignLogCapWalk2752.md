# A successful offer list reaches a selected lower report

## Approach

Thread the list through the existing search invariant. For each remaining
head, locate the next physical callback and identify its packet answer.
Only nonempty lists require a move. An exhausted list cannot witness
success.

## Estimate

Assign each move its actual span bound plus 12,244 instructions for the
callback. The search credit decreases by the span bound. One list cell
disappears on each continuation, so the total is bounded by the initial
credit plus 12,244 times the initial list length.

## Proof

Induct on the list. Transfer the environment and pad to the callback.
Use winning to split immediate selection from a surviving suffix.
Compose the stopped prefixes on a continuation, preserving the original
frame through both transfers. An installed order starts from zero pad
and fits in the initial slot credit. The builder and setup prefixes are
charged once. The result establishes a selected report under an ordered
heap invariant. The existing cost-only search invariant does not identify
packet answers or exclude vetoes.

## Lean

SignLogCapWalk2752 defines Ordered and OrderedAfter and supplies
ordered_win and request_win. The script checks telescoping budgets.
