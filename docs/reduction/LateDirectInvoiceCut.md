# Short terminal prefixes at 2,752 bytes

## Approach

Use the [lifted states](LateDirectTags.md) and the original price
choice in each of the four dates. For kept invoices let j = k+d,
where k is the active count and d is the total bivariate degree.
At loads up to eight use the original fine rates throughout. At
larger loads keep the fine rates only for j < 5. For j ≥ 5 the price
already ignores the outgoing bit and the split of d. Replace each
rate-list pair by two copies of its maximum and use a single pooled
rate. Keep the original number n−k−x of factors and the original
price argument x+y+z.

## Estimate

Run `python3 -I -B docs/reduction/scripts/late_direct_invoice_cut.py`.
The [script](scripts/late_direct_invoice_cut.py) uses the rounded bank
after pooling. It reuses the invoice eligibility test, takes the
minimum only after summing the four dates, and repeats the lifted
replay with the same stored precision.

All 66 opening checks pass with minimum margin 1,976 ppm at load 20.
High direct contributes 671,288,054 ticks. Including 16,334,585 low
direct, 89,609,654 projected and 384,789,314 incomplete gives
1,162,021,607 ticks, leaving 37,549,337.

At load 20 the worst opening ratio was 1.015024 with the diagonal
bound starting at j = 3. Starting at j = 5 brought it to 0.998024.
All loads together need only 4,287 of the 121,907 terminal fine codes.
The small loads require j through 8. Dropping 117,620 entries saves
617,505 hexadecimal digits of body data at 21 bits per entry. This
estimate excludes possible header savings. No rate bank is changed
by this experiment.

## Math for the proof

Write the fine product as

    P(E,T) = ∏ᵢ (1 + aᵢ E + bᵢ T).

Put cᵢ = max(aᵢ,bᵢ) and V(Z) = ∏ᵢ (1 + cᵢ Z).
By induction on the list of nonnegative factors, P is coefficientwise
at most V(E+T). The coefficient of Eᵉ Tᵈ⁻ᵉ on the right is
binom(d,e) times the coefficient V_d. Equivalently the same inequality
follows by applying Pascal's identity when appending a factor.

Fix the date, incoming bit, k and d in the suffix. For an outgoing
count s the price is the pooled price at (s,min(n,j+x+y+z)−s).
Call it H(s). For exact nonnegative rates A(e,d−e,o,s), the suffix
term before its common positive scale is at most

    V_d ∑ₛ H(s) ∑ₑ binom(d,e) ∑ₒ A(e,d−e,o,s).

The last two sums are exactly the flag-merged pooled rate checked
at (date offset, incoming bit, k,d,s). Use its rounded upper bound
once. This comparison starts with the exact rates on both sides.
Separately rounding the fine rates and then summing need not give
the same ordering. For j below the cutoff, the original fine
comparison still applies, including the flag when the price uses
it. The positive scale, four-date sum, minimum with the other
invoice and repeated rounded steps preserve the upper bound.

For the pooled rate check at offset three, write the three prefix
tag channels at output true as C₀,C₁,C₂. By
[the fourth formula](../../src/Uniform2754ChainPrefixProofLastCoeff.lean)
their required sum is C₀+2C₁+C₂. In the
[gather calculation](../../src/Uniform2754ChainFootprintGather.lean),
a used mask contributes only C₂. For an unused mask the sum becomes
4g(true)+4(g(false)−g(true)) = 4g(false), by the existing thin
inequality. Thus the same fused binomial calculation can be used
with the unused-mask payment changed to 4g(false). The pooled
prefix value alone would omit one copy of C₁.
