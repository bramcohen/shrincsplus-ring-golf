# Counted lower reports at 2,752

## Approach

Use the same count predicates on both sides of a lower search.
Require allCounts at the launch and include it in the search
result alongside the report. The report still uses the ordinary
extra path, seed and log frame.

## Estimate

The table facts add no steps. Each report includes launch and
search, leaving 3,082,492 ordinary cycles for the remaining work
of its row.

## Proof

At the report endpoint retain the table facts separately from
the report frame. A successful handoff preserves each count cell
because its address lies within the retained interval. A failure
uses the table facts directly when restoring Carry.
