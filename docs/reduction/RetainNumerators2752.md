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
It can be reproduced with the script above and one load argument.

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
