# Counted startup to the first scan at 2,752

## Approach

Start at the narrow row table with the counted state, original
seed words and saved path. Run the table loop and one seed query,
then invoke the capped first resume.

## Estimate

The narrow table takes 3,589 ordinary cycles. Seed preparation
takes 19, the reply takes 10, and the first resume takes 33.
The total is 3,651 ordinary cycles and one hash block.

## Proof

Transfer the pre-seed facts through the narrow table footprint.
The seed call reads the original message and query words. Use
the fixed hash at that query to obtain the actual reply state.
The finish stores preserve the failure log, path, high memory and
both low seed words. The two counters are zero. The first resume
therefore reaches Ready at zero.

## Table construction

Use both Counts.Done and the exact Narrow.Done, including all
398 differences. The seed writes lie below 0x10000, so
allCounts.from_rows applies to the state just before first resume.
