# Late incomplete without matrix literals

## Estimate and scope

On d567274d44 the private dependencies of
Uniform2754ChainLateProofDpIncompleteClosed include 239394251 bytes in
21 RateData modules, 257569185 in 19 RateFixed modules and 324460 in 19
RateCells modules. Bypassing those removes 497287896 source bytes.
The other private inputs total 22516193 bytes, including 66846 bytes
of Sides. These are static sizes, before accounting for imports already
shared with other roots. The 132 public RowsN modules total 377274 bytes.

The plan is to compute the exact rounded word by a finite sum over the
alphabet rather than storing any of these three tables. The new general
proof should be tens of KB. At most five triangular banks with
395560 digits each and the 1740 top digits are needed. The two second
banks with starts ≥ 2 vanish for e > 0, so the true count is lower.
Do not mistake this for a time estimate. Even one dense middle column
can touch 10^4 coordinate tuples per signed mask sum. Repeating all
columns in 132 independent reductions is the risk. Test the smallest
row and a central split before committing to a full replay.

The target is still 384789314 incomplete ticks. Adding 723609753 direct
gives 1108399067 before projection. The weightedLateAt producer in
Uniform2754ChainLateProofDpWeightedClose also charges 89609654 projected
ticks. The total is 1198008721, leaving only 1562223 below 1199570944.
For example, an incomplete quote of 475961191 would fit a two-item
ledger exactly but gives 1289180598 on the actual ledger. The largest
admissible incomplete quote with those two other bounds is 386351537.
This approach
preserves the existing proposals exactly. Their validity still requires
the finite RowChecks. The estimate does not assert those checks ran.

## No matrix cache

In Uniform2754.LateProduct.Fast the following replaces a fixed matrix
literal for every requested channel.

```lean
def formulaRate (u b e l : ℕ) (i o : Bool) (t : ℕ) :=
  (2^544, Box.eval u b e l i o t)

theorem formula_read {u b k e l t s : ℕ} {i o : Bool}
    (hb : b < 8) (h : k+e+l ≤ 28) (ht : t < 3) (hs : s ≤ k+e+l) :
    Raw.readRate (formulaRate u b e l i o t) k s = K u b k e l i o t s
```

Apply Box.eval_eq, Fold.eval_eq and fixed_read. The first equality sums
the signed coordinate boxes. The second truncates the common degree
column only after summation. The last reads the specified digit at
the fixed radix. No assumption about absence of cancellation is used.

## Closed bound for the normalized channels

For radix r of block b and j = k+e+l ≤ 28 the channel evaluated at
one is at most 64 r 512^4 (128 r)^j. Use the proof of channel_bound
in Uniform2754LateProductRateBand with the actual r and degree. At
the unrestricted tuple each offer is ≤ 64 r, each pair sum ≤ 128 r,
and the center ≤ 128 r. A reserved slot consumes two labels and
costs at most 128 r (16 r + 64 r). Its two falling factors are at
most 28². Since 28² · 128 · 80 ≤ 512 · 128², it costs at most
512 (128 r)² including the choices of labels. An unreserved slot costs
two, bounded by 512. Impossible reservations contribute zero.
Apply this to the two slots of each lane. Multiplying the two lane
bounds by the center power and histogram mass gives the result before
the factor 64. The last factor allows 16 masks and a factor four per
line. This method bounds the positive mass before signed evaluation.

Each survivor coefficient is bounded by evaluation at one, by channelPoly
and nonnegativity. A premium lane adds two such coefficients. Write
D = 4 (16 r)^(j+1). The resulting bound after dividing by D is
2 · 512^4 · 8^j ≤ 2^121. Consequently

```lean
theorem laneCap {u b k d e r : ℕ} {i : Bool} (hb : b < 8) (hk : k+d ≤ 28)
    (he : e ≤ d) (hr : r < 4*(k+d+1)) :
    count u b k d e i r * 2^304 ≤ 2^425 * Dot.unit b (k+d)
```

Construct each digit as the ceiling of count times 2^304 over D.
It is ≤ 2^425 since the bound is integral. Encode in radix 2^768
at index e L + (L−1−r), with L = 4(j+1). This is exactly the ceiling
and lane order of the public words generator.

## Why the product still fits

A bound on the total sum of every coefficient of the product would
lose too much. Use the degree in DirectKernel.bundleMiddle. For fixed
output degree t and continuation index j, the required input index is
t − (L−1−j) if nonnegative. Its quotient and remainder by L determine
the group and lane uniquely. Hence there are at most L contributions
to any one digit, even at a group boundary. Equivalently, for fixed j
reduce the sum filtered by degree to a singleton or the empty sum.
The existing fits check bounds the other factor by 2^336. Therefore
every coefficient is at most 116 · 2^(425+336) < 2^768.
Use Alias29.Radix.extract after grouping by degree. At the middle
degree the existing alignment theorem recovers the requested dot
product. This justifies increasing the sufficient bound in RateOK from
408 to 425 while leaving all executable prices, shifts and tests intact.

```lean
theorem diagonalCarry {G L : ℕ} (v : Fin G → Fin L → ℕ) (a : Fin L → ℕ)
    (hl : 0 < L) (len : L ≤ 116) (hv : ∀ h i, v h i ≤ 2^425)
    (ha : ∀ j, a j ≤ 2^336) (g : Fin G) :
    Alias29.Radix.unpack (2^768)
      (Uniform2754.DirectKernel.bundle (2^768) v *
       Uniform2754.DirectKernel.columns (2^768) a) (g.val*L+(L-1)) =
      ∑ i, v g i * a i
```

Use a separate proof of diagonalCarry for the one-column late product.
The general multi-column carry theorem and other users are unchanged.
Once ValidRates and RowChecks are supplied for the computed bank,
SeriesChecks.ofRows and weightedIncomplete_of_series consume them
directly. This removes the raw and rounded literal obligations together.
