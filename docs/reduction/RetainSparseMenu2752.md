# Sparse menu products for 2,752

For a fixed total D, window index i and extra count a, expand the
left and right tickets at each shared count r. With left size z and
index h, the only corresponding right size and index are

    e = D-z+a+r
    j = i-(h-r).

Keep r at most h, z at most D, h-r at most i, and j at most e.
The left coefficient is choose(h,r) when r fits z, otherwise zero.
The right coefficient is the falling factorial of e-a of length r
when a+r fits e, otherwise zero. The short region requires both
sizes at most twelve. A left size above twelve selects the early
region, and the remaining pairs with right size above twelve select
the late region.

Thus each surviving pair has exactly one region. The direct evaluator
retains the three terms separately to match the existing sparseFast
identity, guarding each expensive product with its weight. It scans
at most 3(q+1)^2(q+2)/2 inner candidates per joined group, 588
at q=6 and 37845 at q=28. Substitution of the exact binomial and
falling factorial, and the scale factor (1024 times 2^32)^(q-size),
gives the same integer for all ticket functions.
