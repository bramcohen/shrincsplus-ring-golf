# Reusing load-six prices at widths 32 and 64

For a fixed load, only the mass calculation changes with width in
the final contraction. Both widths use the [same profiles](RetainColdClip2752.md)
as width 16 once the omitted selectors are filled in. The terminal
scale is $(4096,1)$ at all three widths. The selector entries and
their tariff depend on the counts, flags and tags. Substituting the
same inputs at another width leaves the selected rows and prices
unchanged. A missing selector can always fall back to the full
catalogue. This preserves the value even for a key outside the
support used to prepare the shorter lists.

The [block generator](scripts/RetainWideBlocks62752.py) partitions
the previous output by total degree. It computes the ordinary columns
of each list and splits the longer lists at consecutive positions.
Appending the resulting column lists preserves their action on any
continuation by additivity. Equal columns across two cuts can remain
separate. Fresh columns enter once, scaled by the ratio of deck
units. For the larger bands the four disjoint predicates
$\min(x,3)=i$ for $0\le i\le3$ cover all columns at that degree.
A radix sort after concatenation preserves the weighted sum.

The [last-stage check](scripts/RetainWideRows62752.py) reads the
resulting output literals. It uses the [same window identity and
integer target](RetainFinalWindows62752.md) with the corresponding
width in both deck units and the pooled weight. The integer totals
agree with the independent [forward calculation](scripts/RetainExactSix2752.py).
The natural targets give 13,499 ticks at width 32 and 111 ticks at
width 64. The empty degree-zero band contributes zero at both widths.
