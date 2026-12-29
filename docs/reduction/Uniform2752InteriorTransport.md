# Sharing exact transport arithmetic across bands

[Transport](scripts/Uniform2752InteriorTransport.py) keeps each band's
prices. Its input is the selected donor vector at each date in each
band of one group. Every flag masks the same dates across bands. Once
a donor date is ready, compute its contributions to every later lag
and cache them. Keep the ordinary and guard templates separate.
Only the guard at site 44 needs the guard template, for donors at
dates 25 through 35.

## Packing the linear forms

Use the coordinatewise frontiers at the end of
[Frozen](Uniform2752InteriorFrozen.md). Give every short path one
index shared by all its lags. There are 48 paths for ordinary lags
10–13 or 130 paths for guard lags 9–13. Each of lags 14–19 has a
separate frontier. These lag lists have lengths 7, 6, 5, 4, 3 and 2.
Concatenate the lists ordered by lag, giving 219 or 677 rows.

For B bands, let H = 2^48. Put the B donor amounts for coordinate i
in one integer Aᵢ, least significant band first, one digit per band
in base H. Let Tᵢ have digit j equal to coefficient i in row j,
in base H^B. The eight products in

    Σᵢ Aᵢ Tᵢ

give every dot product for the date in every band, with band b of
row j at digit Bj+b in base H. This follows by distributivity. Each
coefficient digit is a scalar, so multiplication doesn't mix bands.
Check every donor amount is below 2^32. For each lag take the largest
row sum. The sum of those maxima plus 15 for the individual early
terms, multiplied by 2^32, is below 2^47 for both templates. The
prototype checks this inequality. It excludes carries in the products
and sums. An implementation can use scalar evaluation if a donor
exceeds the input bound.

## Taking maxima

Reduce the six independent long lists once per donor. At a site, sum
the enabled short vectors at equal path indices, then reduce over
paths. Add the enabled long maxima and the early terms. This respects
the common path through lag 13. Maximizing short lags individually
can be expensive in J.

For a reduction, split the path list into two halves, padding the
shorter with zero, and repeat until one path remains. Each comparison
is simultaneous over bands and corresponding paths. With G equal to
the repeated high bit of each lane use

    t = (G + x − y) AND G
    mask = t − (t >> 47)
    max = y XOR ((x XOR y) AND mask).

Each lane subtraction stays nonnegative and below H. The high bit
therefore tests x ≥ y. Subtracting its shifted copy produces 47
one bits precisely in the selected lanes. Zero padding is valid
because the scores are nonnegative.

Run `python3 -IB docs/reduction/scripts/Uniform2752InteriorTransport.py`
to compare against the scalar transport. Tests cover 144 boundary
and random batches plus 651 distinct batches from the actual rate
calculation in three groups. This establishes agreement on these
inputs. A Lean runtime saving has not been measured.
