# Share the saturated SmallV terminal suffix

W19.34 is confined to the 28 terminal literals t16_11 at
315d20a4c. They were excluded from the W19.33 body count.
The same replacement also works if all original bodies remain.

Let R=2^256, U=2^244 and h=n−3 with natural subtraction.
For load n retain only the low four fields as a numeral L.
Use eval% on the following expression to produce the terminal
natural before deriving the other words.

    L + U R^4 ((R^h−1)/(R−1))

Indeed the quotient equals the geometric sum of R^i for i<h.
Multiplication by R−1 telescopes to R^h−1, and R>1 allows
exact division, including the empty sum. Since L<R^4 and
U<R, the added digits occupy precisely positions 4 through n
for n≥4 and leave the first four positions unchanged. No new
nonzero digits occur above n. For n≤3 simply keep the original
word as L. The pilot checks the entire expanded numeral in
each case, including the high remainder. Thus the input to
every backward step is preserved by the induction in W19.33.
Keep allEnd and its endCheck against ChainGuard.seed unchanged.
There is no need to infer a numerical equality from an upper
bound on the terminal cost.

Run scripts/ReaderSmallForms2752.py. All 28 complete files
remain identical after expansion. The 325 repeated fields
reduce the literal total from 27771 B to 6946 B. Reserve
2825 B of the 20825 B gross saving for the helper and calls,
leaving 18000 B net at 0 μG and +3 CPU seconds modeled for
the 28 expansions. Check elapsed time on the queue before
taking credit. Exclude any overlapping elimination of these
terminal numerals.
