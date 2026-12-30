# Independent exact comparison against the common numerators

## Approach

Use the integer calculation of RetainExactSix2752. Avoid materializing
all the ordinary input terms by inserting each digit directly into
the counter for its normalized column. The script
scripts/RetainNumerators2752.py compares the integer total before any
division with the published m·2^e. This is an estimate for the Lean
work, with no claim that running Python establishes a Lean theorem.

## Proof of the comparison method

At step b the fresh multiplier is deck(u,1,q)/deck(u,b,q), initially
one. The script checks that the step unit times the next deck equals
the current one. Thus multiplying the fresh multiplier by the step
unit gives the next multiplier, without division. Ordinary rows
already carry the common denominator. Each arrival digit of total
n = e+l is multiplied by its source mass. The destination depends
on k, x, the x tag, the remaining count min(y,q−k−x−n), its reset
tag, e, l and the two incoming flags. All other fields have been
consumed by the digit. Consequently merging these keys before
applying the rank terms preserves the value by finite distributivity.
The same argument permits omitting zero states. The direct mass
uses flag two, disjoint from the Boolean output flag, so inserting
it cannot overwrite any propagated mass. Its scale is the multiplier
after six steps. The seventh scale is independent of width, allowing
the final fee cache to be shared. The uniform first-strip floor
justifies the degree cut used for this last sum.

## Integer checks

The table gives the bit length of the positive difference between
the published numerator and the exact numerator at each width.
Use the script above for loads 6 through 15 and the panel script
below for loads 16 through 20. Each accepts the load as its argument.

| Load | Width 16 | Width 32 | Width 64 |
| ---: | ---: | ---: | ---: |
| 6 | 1688 | 1711 | 1734 |
| 7 | 1897 | 1924 | 1951 |
| 8 | 2104 | 2136 | 2167 |
| 9 | 2311 | 2347 | 2382 |
| 10 | 2518 | 2558 | 2597 |
| 11 | 2725 | 2769 | 2812 |
| 12 | 2932 | 2980 | 3027 |
| 13 | 3138 | 3191 | 3242 |
| 14 | 3345 | 3402 | 3457 |
| 15 | 3551 | 3612 | 3671 |
| 16 | 3758 | 3823 | 3886 |
| 17 | 3964 | 4033 | 4100 |
| 18 | 4170 | 4244 | 4315 |
| 19 | 4376 | 4453 | 4529 |
| 20 | 4582 | 4663 | 4743 |

## Streaming the terminal contraction by destination count

The terminal caches can be released between destination counts. At
load 15 the unpartitioned run used about 3.5 GB. At the next load
we want to keep just one count's quote, line, tariff, price and
joined tables live. In each of the first four tables the destination
count c is an argument, and in the last table c is determined by
k,e,l. No cache entry in those tables can be needed at two different
counts. In scripts/RetainPanelNumerators2752.py the three source
tables instead share one index with a vector of three masses. Missing
entries have mass zero.

For a fixed source let K = k + max(x,minimum). When K > q the sum
vanishes by the floor argument. Otherwise put N = q−K+1. For any
array F(l,e), the sum over l < N and e < N−l equals the sum over
r < N and l < r+1 of F(l,r−l). Indeed both sums are empty at zero.
On passing from N to N+1, append one entry at e = N−l for each
old row l and the singleton at l = N. This adds exactly row r = N
of the second sum. This induction uses just distributivity of
addition across a finite sum.

At r = e+l the digit index is (q+1)l+e, with remainder e and quotient
l since e ≤ r ≤ q. The weight guard holds by r ≤ q−K. The two powers
in the weight are constant over the diagonal and factor out as
4096^(q−r) times 23120^(q−(k+r)). The remaining product is the
incoming digit times the tagged row sum, including when the digit
is zero. Thus compute the powers once per diagonal instead of once
per pair, at most 29 pairs of powers instead of 435. The checked
identity needs only induction on natural sums and arithmetic on
indices, independent of the numeric values of all tariffs.

For the streamed version put c = k+r. Equivalently loop over
0 ≤ c ≤ q−minimum and retain exactly 0 ≤ c−k ≤ q−k−x using signed
subtractions. Each admissible pair appears once. For fixed c and r
the powers also factor out of the sum over sources. The incoming
digit at step seven and the terminal tables are width independent,
so the same scalar contraction acts on each component of the mass
vector. The three answers remain separate throughout.

At load 10 all three complete numerators agreed with the original
implementation. Peak resident memory reported by time -l went from
677,183,488 to 412,286,976 bytes in the two local runs. Lean's
reindexRows in RetainDiagonal2752 (in namespace RetainPacked2752.FloorLane)
and RetainDiagonalPrice2752's diagonal_eq cover the within-source
identity, without relying on the cross-source cache layout.

At load 16 the panel run took 3094.59 seconds elapsed and used
2,405,892,096 bytes maximum resident memory for all three widths.
Each exact numerator was positive and strictly below its cap.

At load 17 the panel run took 5317.27 seconds elapsed and used
3,157,295,104 bytes maximum resident memory. A separate comparison
of the output integers with the published bounds confirmed strict
inequality for all three widths.

At load 18 the panel run took 5129.17 seconds elapsed and used
2,626,387,968 bytes maximum resident memory. Reading the three saved
integers independently of the panel loop gave positive numerators
below their published caps and the gap lengths shown above.

At load 19 the panel run took 6180.23 seconds elapsed and used
3,327,721,472 bytes maximum resident memory. A second pass over
the saved integers confirmed the three strict inequalities and
gap lengths.

At load 20 the run took 7747.02 seconds elapsed including a pause
and used 4,173,316,096 bytes maximum resident memory. Rechecking
the saved integers confirmed the three strict inequalities and
gap lengths. The checks now cover 45 of the 69 comparisons.
