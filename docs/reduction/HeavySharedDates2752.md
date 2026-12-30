# Sharing exact pooled layers across final dates

Use one width, load and cut. A layer at time T contains the states
after steps 0 through T−1, together with the running loss. The
initial layer uses only width and load. For two final dates j,j'
assume T+8 ≤ min(j,j'). Use either of these sufficient conditions.

* T is at most both starts.
* Start, block and grouped flag coincide.

For t<T neither date is final and neither rebate can have started.
In the first case the reset is the identity, the age is t, fresh
rates use the virgin price and no flag can be written. In particular
the actual values of flag, block and grouped may be different.
In the second case reset, age, activation prices and flag writes
agree directly. In either case all the moves, in their original
order, agree. The closing test is just t%4=3 and the rank oracle
takes the same t, false and masks. Thus both the ordinary edge
list and the closing parcel and output lists agree, including
prices, shifts, sorting and rounding. The growth and allowance
also agree. Induction proves equality of the complete pooled run.

For j=36 through 43 use 36 through layer 24. For j≥38 use 38
from layer 24 through 28. For the four adjacent pairs use their
even date through layers 28,30,32,34 respectively. Resume with
the actual date through layer j+1. The second condition applies
to these pairs because their block and start agree and the loads
are at least 29. In particular step j−8 of an even date is never
shared with its odd neighbor. In the arithmetic expression the
intermediate results can be let-bound once per width and load.

Counting calls from the complete pooled replay of HeavyClosePool
with the same cut for all eight dates at each width and load,
this selects 6120 of 16524 steps and 1611514522 of 2282253289
positive emissions. The estimate assumes sharing of intermediate
results and is not a measurement of Lean reduction time.
