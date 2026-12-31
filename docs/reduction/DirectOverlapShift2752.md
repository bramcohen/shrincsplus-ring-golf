# Packed shifts for direct front overlap

Use [DirectFactorFees](DirectFactorFees2752.md). Fix q,K and a
front mask or the coarse maximum. Write N=q−K. Select a front
array x(D,H) according to one of three modes.

* Short uses low tickets and keeps D≤12.
* Early uses high tickets and keeps D>12.
* Late uses high tickets without a degree restriction.

Set the omitted entries to zero. In the first two cases use
the resulting array only for w+s≤12. In the last case use it
only for w+s>12. The original selection of high or low is
therefore unchanged. For all d+w≤N define vectors on i=0..d.

    T(d,0,i)   = i! x(d,i) 2^(8i−51d)
    T(d,w+1,i) = T(d,w,i) + 2 T(d+1,w,i+1).

Then the front factor in DirectFactorFees is exactly

    A(d,w)ᵢ = (d!/i!) T(d,w,i).

Indeed the recurrence expands by Pascal's rule to

    T(d,w,i) = ∑_{r=0}^w choose(w,r) 2^r T(d+r,0,i+r).

After substitution the power of two is 8i−51d−42r. The
multiplier is d! times choose(w,r)(i+r)!/i!, namely
d! (w↓r) choose(i+r,r). The restrictions on D=d+r implement
the three overlap ranges. No alternating signs occur.

## Packed implementation and accuracy

For a desired precision B use the ceiling at B+98 fractional
bits at the base only. In the integer recurrence pack at stride
W=45 plus the maximum base-integer bit length. A row at w
has each digit strictly below 3^w times the base power of two,
by induction. Since 3^28<2^45, no carry occurs and each step
on whole words is

    word(d,w+1) = word(d,w) + 2 (word(d+1,w) >> W).

The discarded digit has index zero, exactly as required. One
can overwrite in increasing d order at each w. After reading
digit i multiply by the integer d!/i! and divide upward by
2^98. The resulting integer a satisfies

    ceil(2^B A) ≤ a ≤ ceil(2^B A)+1.

In fact the base approximation contributes strictly less than
3^w d! / (i! 2^98) units at precision B. The maximum of
3^(28−d) d! occurs at an endpoint since the successive ratio
(d+1)/3 increases. Both 3^28 and 28! are below 2^98. The
final upward division adds less than one further unit.
Consequently choosing B=b₀+1 gives the accuracy 2^(−b₀)
required by DirectFactorFees, including at exact powers of two.
When the rear stays at b₀ fractional bits, account for one
additional denominator bit in the final products.

The unfiltered work for one x is (N+1)(N+2)/2 packed words
including the base. Use one triangular pass per mode. In
particular the r loop on every coefficient disappears. This
does not remove the final per-digit scaling. Saturation at
a terminal price index must follow the shifts, since indices
above that cutoff can still shift down.

## Integer replay

    python3 -I -B docs/reduction/scripts/DirectOverlapShift2752.py

At q=22 and B=122 the comparison with left_sums covered 26715
rows and 207304 digits across all used modes, masks and K.
All compared as claimed. SHA-256 of the index and value lines
in the driver is
`a074a0fedc08d545e979e6c2da46f9d504e6ff426aaf61c88e2da19ae88bd4eb`.
The check reused the two prepared ticket tables. The preceding
estimate gives the same two-tick fee excess bound as
DirectFactorFees without charging an additional μG allowance.
The combined kernel time remains open.
