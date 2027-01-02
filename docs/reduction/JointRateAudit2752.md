# First payment at the actual rate

Use the actual flag and center count of the first block to choose
R = Front.rate n cap in the trace menu. On the nontriple branch
pick menuAt q R. The diagonal choice avoids a false monotonicity
claim about changing the small list length. With an upper endpoint
R' one may instead hold the R' menu fixed while raising the falling
price to R'. That argument does not compare two different menus.

## Grid audit

Run python3 -I -B docs/reduction/scripts/JointRateAudit2752.py. The
SHA256 covers stdout. For q=4,…,28 and 0≤R≤2q+4 the full reference
sieve at R fits the nonsimple frozen grid including extra samples.
All 200 intervals attain the exact componentwise maximum in the grid.
Of 19425 coordinates over 925 rates, 3094 tie at zero, 3577 tie
positively and 12754 have strict room. Endpoint alone misses **19**
comparisons with separately optimized menus. At q=14, first=0,
column z=5, R=22 versus endpoint 24, the respective numerators are

    249293592692355288857149089554285764380245332311959645550585
    248005631408879679483737250618925427713017485369062165765485

No additional grid samples are needed in the current plan. This
validates the reference inequality numerically. It is separate from
the direct comparison to upperRef below. One run took 42.34 user
CPU seconds and 235945984 peak resident bytes.

## Supplying Catalog.grid_bill

Assume the physical catalog is Supported with sets S all in the
same near class z, col S = 7f+z with f≥min(first,2), and actual
known caps. It is enough to include the sets arising on some true
draw for the fixed data, but keep all of them together. Let b=q.
Fix i erased interior arcs and h≤7. Write U=2^224 and Dᵢ=91·26^i.
In Prices q i use these entries, zero outside their stated ranges.

* A short key k with length i≤5, eligible column, and i≤h gets
  k.2.2.2.2 times entry h−i of mxOf q R i (menuOf caps k),
  divided by Dᵢ U. An eligible column is 7f+z for
  min(first,2)≤f≤2.
* For group (M,e,col) in domain q i use an eligible column and
  low≤min(128,maxGap M e). If min(i,7)≤h, use entry h−min(i,7)
  of bestZero at i=0 or bestAt otherwise on profilesFor q R caps M e
  with length 8−min(i,7), divided by 26^i U.

These are nonnegative and satisfy stop. For a pick from S write
m=|S|, g=|missing S|, c=firstBudget q S, k=menuAt q R S.
Use the first batch with fixed arcs S, gaps S of size 4g by depth_nine,
denominator ∏_{l<k}(c−8l), and all supported small lists. Use the
existing Encoding with n=28. The extra fields on each small tag
are m and ByDate.order of the list position. They are determined
by S and the tuple, so they introduce no multiplicity. The small
tag need not carry S itself because the large indices already recover
it. Disjoint copies of large indices per S give Separate. At equal
dates use localRank for large ties and ByDate.order for small ties.
An unused tag outside Small.inside may be assigned a valid dummy
first request since Encoded.role constrains only inside tags.

By menuExact the small loop succeeds and its length is unchanged by
clipping. The signed input to small can be replaced by its positive
part since both nonpositive cases immediately return k=0. If g=0,
the required budget is zero by required_le and the empty residues,
so k=0. After l iterations the numerator is the falling product
through m+l times (3·4g)^l and the denominator is
2048^(m+l) ∏_{j<l}(c−8j), directly by smallLoop. Thus price_level
at R applies. At level t the additional multiplier is

    choose(i+t,i) · k.descFactorial(t) · 1024^t / max(1,104g)^t.

Its consecutive ratio has numerator (i+t+1)(k−t)1024 and
denominator (t+1)max(1,104g). For h=min(7,i+t), levelsLow returns
the rounded value at t if h<7. Otherwise levelsTop begins at
7∸i, takes every increasing step up to the first nonincrease or
k, and pays t by Cell.tail. The low loop has seven steps available,
the high loop k steps. Both suffice. Hence the chosen levels entry
divided by U covers levelValue, including zero falling products.

For a short S use short_pick. Its key hits the actual remnant,
its menu contains the actual profile, and its premium numerator is
k.2.2.2.2 over 91 (here k denotes the bin key). Thus mxOf covers
the required level and the short charge pays the pick. For a long
S use remains and group_mem. Deleting interior arcs preserves
premium, ends and column. Deletes.gap bounds the queried low by g,
with equality at i=0. The long budget is exactly the positive
part of the signed threshold in profilesFor, and gap_mem supplies
g in the gap list. Hence bestZero or bestAt pays the required level
after multiplication by the remnant premium. This proves pay.

For cap sum first over keys. Short coefficients multiply exactly
the entries of extraRef before division by Dᵢ U. Long entries use
row=bins and the further divisor 91 in longBill. Extend the domain
to the sums in partialRef by nonnegativity, using M≤q≤28. The
division ceiling can only increase each contribution. Sum over i
and eligible columns to get at most

    (∑ eligible f, HRef q R caps h (7f+z)) / U
      ≤ (upperRef q R first false K)[z] / U.

The maximum over h is outside the column sum. Thus grid_bill gives
one payment for the catalog. This uses the physical catalog conditions
above and the reference forms of the bins. It does not establish
the whole ledger, the triple branch, or successful kernel evaluation.
