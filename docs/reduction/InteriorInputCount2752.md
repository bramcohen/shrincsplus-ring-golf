# Distinct inputs in the frozen 2,752 plan

## Approach

Project a rate input to its first five fields, in declaration
order (u, q, e, j, triple). This is a lower bound on the number
of different inputs, so comparing functions such as tariffOf
is unnecessary. The count script reads the base-six plan through
the existing plan reader, including its digest check.

## Estimate

The 3,825 groups generate 9,704 bands and exactly **9,704**
different projections. The 198,664 ordinary slots therefore
remain unchanged by equality caching. At 4.5 seconds per band
this costs 12.13 hours before key modules. Omitting triple
would leave 6,054 keys, including 3,650 pairs, but this changes
the direct allowances and the endpoint of the front interval.
It cannot establish equality of the inputs.

## Proof

Each group has a different (u,q,j,triple) by the nested
enumeration. Within a group the menu is strictly increasing.
Restricting to entries below q and then appending q preserves
strict increase. Thus each added e gives a different projection.
Merging the tariffs updates only tariffOf, so this argument
also applies after merging. Equality of records implies equality
of all five projections, proving injectivity on the band indices.

Run `python3 -I -B docs/reduction/scripts/InteriorInputCount2752.py`.
