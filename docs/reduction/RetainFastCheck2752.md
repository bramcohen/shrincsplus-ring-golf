# First-block checks for the grouped score at 2,752

At q=6 the first block at each width has 27 positive incoming words,
182 nonzero columns and 77 row vectors. The [Python check](scripts/RetainFastCheck2752.py)
uses the seven-stage source stream and extracts digits directly. It
prints the total column weight for each width. For width 16 it also
computes the value at continuation one of the row with k=n=1, all
other count and tag fields zero, and both flags false.

The two early weights on that row are equal. Thus its exact value is
the common weight times the sum of the two sets of matrix entries,
times den^5 (16 times 255)^4. The independent check uses the original
matrix enumeration. The kernel checks use the forward list and the
direct packed row evaluator.

In separate scratch runs the width-16 count and mass checks took
10.43 user seconds and peaked at 2582331392 bytes. The positive
single-row check took 3.79 user seconds and peaked at 1400291328
bytes. Both reported only propext. The runs include the scratch
module and imports. These are component measurements, not timings
for the entire first transition.
