# One multiply per grouped term

Use PB at 3e2f13ae9 with the timing correction 0cc2e83de.
This optional variant costs 0 μG. It merges terms after all the
individual ceilings, then carries the top and the panel in a
single word in the second summation. It does not alter the first
convolution.

## Merging

For a fixed offer list group by exactly (m,role,older,shift).
For each address z set w'(z) to the sum of its integer weights.
Induction over the input list proves that the grouped weighted
sum against **every** function on addresses equals the old one.
Apply that statement twice, to the top and to the shifted panel,
after fixing the split. Retain the metadata for all original
addresses. Combining fractional multipliers before taking ceilings
would fail this equality, for example two terms of weight 1/2
round to two separately and one together.

## Packing with a separate top field

Use R=2^144, D=R^72 as in PB. Check the stronger scalar bound
for each generated offer

    pay + 2^135 ∑ w'(z) < R².

The first contraction already proves each incoming top a
is below 2^135. In every run slot put the 51 panel digits of
H first, followed by four copies of a in digits 51 through 54.
Use a + (a << 144), then add its shift by 288 before shifting
the result by 51·144. Slots do not overlap. For a term shift s
between zero and three inclusive shift the whole word right by
144s and mask to digits 0 through 47 and digit 51 of each
slot. The low digits are the requested panel and digit 51 reads
a copy of the same top regardless of s. Broadcast pay to these
same positions. Multiply each masked word by w'(z) and sum.

The top need not be known to fit one digit at this point.
Write the formal sum in each slot as

    ∑ (r < 48), p_r R^r   +   u R^51.

The scalar check gives u<R², and dominance gives p_r≤u.
The first summand is below R^50 since it is at most
(R²−1)(R^48−1)/(R−1). The whole expression is below R^54
and hence below D. No carry can reach position 51 from below
or cross the slot boundary. Thus reading the **whole quotient**
of this slot by R^51 yields the true u. Testing only a single
digit could accept u=R as zero. After checking u+2^68<R the
panel digits are all below R and the usual PB rounding proof
applies without change.

## Cost test

The grouped terms fall from 1885129 to 1678599. Each now
takes one large multiplication instead of two. This does not
halve its cost because lookup, masking, additions and gathering
are still needed. Holding b=1.5 and the other PB assumptions
fixed, the reduction in term count alone would give

    (33/32)·55749.16·(1/4)·1.5·206530/4572309 ≈ 974 CPU s.

This is a break-even allowance for merging and the extra copies
if the per-term rate is unchanged. Keep the original PB forecast
pending measurement. Reserve up to 16000 B of the shared proof
allowance for this variant, or charge that amount separately
if the allowance is exhausted. Proof risk is moderate on top of
PB, mostly the conversion from the grouped word to one slot.

Append --fuse to the ProductBatch2752.py invocation in PB. The
merged report SHA256 with LF is
d10addc59e03e9d7b49fcd45d5aa8d0078213be2cb5096414b6629ea783f8cae.
All 33 exact targets and the 84-row totals match. I tested
both multiplication by the four-copy constant and the indicated
shift-add form. Python user plus system time was 124.13 s for
plain PB, 131.20 s with the constant and 122.36 s with shifts.
These are single runs at different loads and scheduling priorities.
The small difference with shifts is inconclusive. The wider
budget remains open as in NonceProductAudit at 260269343.
