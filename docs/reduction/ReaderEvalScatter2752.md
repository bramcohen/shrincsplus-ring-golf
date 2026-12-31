# Pack twelve signed bins in 312 bits and restore their original weights

W19.46 replaces the row representation of W19.44. Use
the same signed traversal, but keep the twelve coefficients
of multi in consecutive 26-bit fields throughout the mixed
difference. Restore the original 136-bit spacing only when
a nonzero signed coefficient is needed.

## Range guard

Require every count entering the row to be at most radix b
and radix b≤2025. This follows for the used indices from the
count proof in W19.43 or can be tested before selecting the
compact path. The unrestricted rp_cnt_lt alone is too weak.
Retain the original code for a failed guard.

By ReaderEvalPair2752 each bin is at most 2048·2025 < 2^22.
For every w the positive and negative sides of the fourfold
difference are sums of eight such terms. Thus their individual
bin fields e_j,o_j are below 2^25. Set H=2^25 and

    G = ∑_{j<12} H · 2^(26j).

Replace the original rpWidth by 312, replace base by 2^26
only inside multi, and place a copy of G at each w before
adding the plus and subtracting the minus word. Each digit
H+e_j−o_j is strictly between 0 and 2^26. The same cancellation
argument as in W19.44, now applied to the flattened index
12w+j, proves exactness. A 312-bit field equal to G has zero
difference. Skip it before constructing the weight.

## Restoring the spacing

Inside Alias29.FastRows use these targets. The sums used to
construct the four constants need only be evaluated once.

```lean
def spreadBins (z : ℕ) :=
  let copies3 := acc (fun i => 1 <<< (440*i)) 3
  let mask3 := acc (fun i => ((2^104 : ℕ)-1) <<< (544*i)) 3
  let copies4 := acc (fun i => 1 <<< (110*i)) 4
  let mask4 := acc (fun i => ((2^26 : ℕ)-1) <<< (136*i)) 12
  (((z * copies3) &&& mask3) * copies4) &&& mask4

theorem spreadBins_eq (z : ℕ) (hz : z < 2^312) :
    spreadBins z = acc (fun i => ((z >>> (26*i)) % 2^26) <<< (136*i)) 12
```

Write z as three 104-bit blocks with indices a=0,1,2.
The first product places block a of copy b at offset
104a+440b. Each copy has length 312 below the copy spacing
440, so no two blocks overlap and no carry is possible.
The first mask retains exactly block a=b of each copy,
at offsets 544a.

Within each retained block there are four 26-bit digits.
The second product sends digit i of block a in copy j to
offset 544a+26i+110j. At fixed a each copy occupies 104 bits
below the spacing 110. All four copies fit in 434 bits below
the block spacing 544. Thus again there is no overlap. The
second mask keeps precisely i=j, giving offset
544a+136i=136(4a+i). This proves spreadBins_eq. A single
unmasked replication with spacing 110 on all 312 bits
would overlap, so the intermediate mask matters.

For a biased field u, take the integer difference of
spreadBins u and spreadBins G. Distributing the powers
through the signed sum yields

    ∑_{j<12} (e_j−o_j) 2^(136j).

This equals the original quickDiff by linearity of the
four finite differences. The weight product still uses the
original base^12. Substitute under the signed total just as
in W19.44. No signed subtraction is performed on the
compressed field before restoring the spacing.

## Pilot and price

Run scripts/ReaderEvalScatter2752.py with the S sizes.tsv
manifest from ReaderEvalProjection2752. It checks all 27218
biased fields, each positive and negative field, and each
two-stage restoration against direct digit extraction. The
resulting signed transcript matches W19.44 exactly at
9a64fa75958814c51712a721a42ebd4b28ff1309202707bd499f7e68b08b24bf.

At ten positions the packed width falls from 17000 to
3120 bits. Each nonzero difference now requires two constant
multiplications and masks unless already shared. Cache the
restored difference across exponents where possible. Allow
+18000 B total including the signed traversal and guard,
0 μG and zero CPU credit until measured. This replaces
W19.44's price. Risk is high since the restoration costs can
outweigh shorter intermediate words. No credit for any
simultaneous regrouping or change to stored literals.
