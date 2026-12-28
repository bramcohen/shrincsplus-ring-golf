# Terminal rate reuse and degree lanes

## Approach

Start from the [short detailed prefix](LateDirectInvoiceCut.md).
For the fourth date in a block, at j = k+d ≥ 9, charge twice
the checked pooled prefix rate at family 5 and outgoing bit true.
Below 9, use the binomial combination of the exact small rates or
an independently checked upper rate. Leave the other dates unchanged.
Round positive price levels upward to 16 significant bits.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_terminal_reuse.py`.
The [script](scripts/late_direct_terminal_reuse.py) verifies the
fourth-date replacement against the independently rounded pool and
repeats all 66 openings. This removes 15,370 pool codes. Using the
factor two on the entire fourth pool was too loose at load 20.
With j ≥ 9 and exact levels, the high cost was 671,288,054 ticks.

With rounded levels all 66 checks pass at a minimum margin of
1,976 ppm. The high direct cost becomes 671,289,582 ticks.
Adding low direct, projected and incomplete gives 1,162,023,135,
leaving 37,547,809. Storing all 22,761 level codes at 23 bits
costs 130,876 hexadecimal digits before source overhead.

## Math for the proof

Let the exact prefix tag rates at output true be C₀, C₁, C₂,
fixing the incoming bit, load parameters, split and output count.
The fourth terminal rate summed over both outputs is C₀+2C₁+C₂.
By nonnegativity this is at most 2(C₀+C₁+C₂). Multiplying by
binomial coefficients and summing over splits preserves the bound.
The sum inside the factor two is precisely the quantity bounded
by the checked pooled prefix bank. At j ≥ 9 all terminal prices
used in this branch are independent of the outgoing bit.

Increasing a level preserves the upper bound because all tick
components are nonnegative. At positive level x replace it by
ceil(x/2ᵖ)·2ᵖ with p = max(0, bitlength(x−1)−16).
For x < 2²²⁴ the rounded value is at most 2²²⁴. The script
checks the strict bound after rounding as well. With the same
leading-bit convention as the rate table a 23-bit code suffices,
including a reserved zero.

For a fixed block date and set of terminal degrees, let T(d,a,r)
be the rounded level, zero outside the chosen degrees or when
d+a+r > 28. Write B = 2^592. At the empty tick list store

    Z(a,r) = ∑ₙ T(n,a,r) Bⁿ.

To prepend a tick (u,f,g,s), replace Z by

    u Z(a,r) + f Z(a,r+1) + g Z(a+1,r) + s floor(Z(a,r)/B).

At every step, lane d is the charge starting with d selections
already made. The shift requests one more selection. For each
path starting in lane zero with at most 28 ticks, the final
indices obey d+a+r ≤ 28. The list order may be chosen to share
suffixes since each tick is a linear combination of commuting
coordinate shifts and the identity. The sum of the four tick
components is at most 2¹³. Induction gives a uniform lane bound
strictly below 2^(224+13·28) < B, so no carry can change any
lane. Read lane zero after all ticks. Sum over disjoint degree
buckets with their own detailed tick functions before using
the price.
