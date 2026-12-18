# First later repair exposure

Consider a secondary failure at j+f, f≥10, and a prescribed site k levels into its repair, at age i=f+k relative to j+1. Fix the ten-bit prefix Y. Write A=(1024+Y)·2^(f−10), z=2^k. The target at age f is X=A+r modulo 2049, with 0≤r<2^(f−10). Use the **unreduced** X for the incoming bit. In oriented coordinates the repair sites are

* (X−1)z+1024+b for an odd X
* (X+2)z+1024−b for an even X

Here 0≤b<z, plus b=1 at k=0 for the right alternative. It is safe to include that alternative even if a grant later excludes it.

Subtract Az+1024. When f>10, A is even. For consecutive r=2v and 2v+1 the sites lie between 2vz and (2v+2)z inclusive, missing only the midpoint for k>0. Thus their union lies in [0,2^(i−10)]. This is exactly inside the ordinary age-i projected window even for the narrowed test, including reduction modulo 2049. When f=10 there is only one value of X. For odd X the relative interval is [−z,−1], extended to zero at k=0. For even X it is [z+1,2z], extended to one at k=0. This case needs a separate support check. [Enumeration](Uniform2754ChainPostSupport.py) checks the extrema and cardinalities across 126 normalized cases.

These are set inclusions over possible suffixes. The support of a direct hit does not pay the cost of the repair. At a fixed suffix intersect the selected marker interval with the set above. There are at most min(overlap, max(2,z)) possible distinct sites. An extra density at the first paid site needs to be counted once. Either the label enters by an ordinary direct arrival, it is used for a repair, or its first use is at the guard.

[Pressure](Uniform2754ChainPostPressure.hpp) intersects every relevant lift of the primary marker cell with the later interval. The first pilot visited only the first period and the wrap at zero. Its prices are withdrawn. For a cell width N and a later interval shifted by N/2, visit each translate by multiples of 2049 intersecting [0,(2^c+1)N). Omitting positive translates can miss a marker whenever 2^i exceeds the ring width. For the known first bit restrict the last cell to its lower half.

[Independent scalar check](Uniform2754ChainPostSupport.cpp) instead visits each primary marker, projects its actual starting site forward modulo 2049 and compares against the interval on the circle. Run with POST_MENU=1 and POST_START=10 and 11 separately. All 4,231,168 comparisons passed at j=1 and 27 for all prefixes, depths and marker positions. These tests use q=20 and 28 respectively. They check support and the local weighted count, not the physical replacement argument.

See the [prescribed token comparison](Uniform2754ChainPostEnvelope.md) for the later calculation.
