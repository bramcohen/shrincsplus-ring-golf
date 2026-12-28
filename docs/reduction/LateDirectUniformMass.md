# Bounding each mask separately in the terminal sum

## Approach

The [common mass formula](LateDirectMass.md) can be loosened
to avoid computing the number of masks by weight, or the number
of positive signs. Keep the price maximum for each degree and
activity count. Keep every split of the first eight degrees
where the previous replay needs it.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_uniform_mass.py`.
The [script](scripts/late_direct_uniform_mass.py) uses the same
invoice and continuation solver as the common mass replay.

All 3,120 column bounds hold. The 66 openings pass with a minimum
margin of 879 ppm at load 20. The high direct charge is 672,327,540
ticks. With the same other three charges the total is 1,163,061,093
and the remaining budget is 36,509,851 ticks. The page and invoice
slot counts and the rate storage estimate are unchanged.

## Math for the proof

Write W = 32400 and R = 2025. Use the following upper bound for
either incoming bit and any of the four terminal dates.

    U(k,d) = 1024 W^(k+1) Σ_h d^(2h) (20 W²)^h (16 W)^(d−2h)

Here the index runs from zero through min(4, floor(d/2)).
For the link to the Lean definitions, use `Ending.slicedEq` at
block eight. Each nonnegative difference of two digits is at
most the positive digit. By `unsignedDegree` and `PackedTo.read`
at one, the positive digits sum to the positive polynomial at one.
Reading at adjacent truncations above the degree shows the extra
digits vanish. Use `sumBits` and `unfoldSide` to expand this
polynomial into its mask contributions.

Fix a mask, an alphabet element and an auxiliary mask. At most
one output flag contributes. The orientation is a product of
four integers from {−1,0,1}, so the positive sign is at most one.
The empty-mask multiplier is at most four in all cases. Under
the fit condition apply `manualShort` with the clipped thresholds.
The span count is at most R by counting a subset of the alphabet.
At one, the center is therefore at most W. Each offer has visitor
fee at most W, sender fee at most 2W and a remaining sum of at most
W by the geometric sum of the exit and closing powers. Each band
has at most two offers.

For h occupied sites the four requested factors in `manual` have
product at most 16 (20 W²)^h. Indeed an empty site costs 2,
and an occupied site costs at most 128R (W+4W) = 2 (20 W²).
The role counts sum to 2h. Sum over the binomial splits using
`mergePowers` with the two band totals. This gives the falling
factorial of d of order 2h, zero if 2h > d and bounded by d^(2h)
otherwise. The remaining power has base at most 16W. Thus each
fixed choice costs at most the whole nonnegative sum over h,
times 4 · 16 W^k.

There are at most 16 masks, R alphabet elements and 16 auxiliary
masks. Multiplying gives the factor 1024 W^(k+1) above. This proof
uses the original positive polynomial throughout. The enlarged
bound need only hold before multiplying by the date price maximum.
