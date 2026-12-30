# Ordering the selected sites and realizing the deductions

Take the actual set U=A∪R after collecting a passing list. Each
layout name x has a date and a deduction D(x)≤q. Choose any injective
integer index below |X| on the full finite layout type. Use the rank

    ((date(x) (q+1) + D(x)) (|X|+1)) + index(x).

In either concatenation, increasing the first input strictly increases
the result because the second input is smaller than the radix.
This proves injectivity, monotonicity by date and, on a common date,
monotonicity by D for the order from Labels.increasing. The extra one
in the index radix also permits an empty layout.

For each selected marker take its slot by inverting the order at its
layout name. On the fixed selected pair the chronological deductions
are a bijection to the initial segment, with date nondecreasing in
this rank. The same statement holds on ordinary arrivals of each block
after subtracting the common incoming count. Thus in either class the
slot order agrees with the rank order. Earlier members correspond
bijectively to the integers smaller than the rank, so the number of
exclusions is exactly that rank. Other sites have zero deduction.
For additional arrivals the incoming count is also excluded as in
HeavyPrefixExclusions. These counts concern the specified class only.
Interleaving ordinary requests and first markers makes no difference.

For ordinary arrivals assign ranks by sorting the draw indices of
that block by (date,index). This order is common to all rows of the
same history even though their helper assignments may differ. A sink
of rank h has D equal to the incoming count plus h and uses the date
of that sorted draw. Use the unpermuted draw index to decode the
physical name into the assigned sink.

Select the denial function independently at each actual slot from
the corresponding empty, marker or arrival formula. Cases then holds
pointwise, and Carry.deductions gives the full prefix result. No
deduction formula is required at a site outside U except the global
bound on D used by the price calculation.
