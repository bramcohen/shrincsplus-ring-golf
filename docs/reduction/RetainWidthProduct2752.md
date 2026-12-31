# Clearing two free factors at width u

Use the [grouped root](RetainGrouped2752.md#early-transitions)
with width u in {16,32,64}. For a positive initial count r, let
F = q−r. At step one pick n from those F positions. At step two pick e
of the remaining F−n free positions. Picks from the age-two
group enter their own binomial and rate factors, separately.

The exact factor from the root and these two free groups is

    choose(q,r) (u−1)^F / u^q
    · choose(F,n) u^n / (u−1)^n
    · choose(F−n,e) u^e / (u−1)^e.

There is no rounding in this step. Since n+e≤F and u>1, the
denominators with base u−1 cancel exactly. Put s = 64/u.
Multiply the remaining fraction by s^q/s^q to obtain

    choose(q,r) choose(F,n) choose(F−n,e)
    · u^(n+e) (u−1)^(F−n−e) s^q / 64^q.

The three choices partition the q positions
into four groups (r,n,e,remaining), so
the product of the binomials is at most 4^q. A uniform bound from
that argument is **256^q**, using u^(n+e)(u−1)^(F−n−e) ≤ u^q.
For q≤28 the latter needs at most 225 bits, before lane factors
or the width weight. The equality proof needs no size hypothesis.

The [cross multiplication check](scripts/RetainWidthProduct2752.py)
includes every n and e in range, even when a lane later vanishes.
For q=3 through 28 the largest of its 94,380 numerators uses 206 bits.
The denominator is 2^(6q) in `freePair_root_eq`. This coefficient
does not include either lane charge, any older group weight or
the external width weight.
