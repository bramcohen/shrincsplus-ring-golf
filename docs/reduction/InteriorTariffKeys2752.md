# Completeness of the tariff for every coverage

In the namespaces of [PolyCover](../../src/Uniform2752InteriorBandPolyCover.lean)
and [Tariff](../../src/Uniform2752InteriorBandTariff.lean), the target is

    ∀ (K : Consts) (q left : ℕ), Words.complete K q left = true

In particular there is no need to compute a distinct completeness
certificate for every coverage from Wave. This is about retaining
all emitted terms. The numerical value of the coverage still
matters to the physical coverage inequality.

## Unique keys

Trace the recursion of split K q 3 [] [] left 128 as a tree.
A call always adds a prefix to the accumulator. The invariant is
that the added keys are distinct, have length at most four before
encoding, consist of powers of two through 128, and have exactly
the chosen multiplicities for all previously processed weights.
There is no distinctness assumption on the incoming accumulator.
In a recursive fold, concatenate only the new prefixes when proving
the invariant. The old suffix passes through unchanged.

At 128 and 64 the non-stopping call loops once per n in an initial
part of a range. The Boolean stop flag may suppress later calls,
and it never repeats a call. The chosen n is at most four minus
the current length. All descendants add only smaller weights.
Consequently all new terms in that child have multiplicity n of
the current weight. Distinct children have disjoint keys, even
if one child stops immediately at left=0 or length four. A call
stopping before branching adds exactly one term. Fuel zero adds
none. This reduces the invariant to the call with w=32.

At that leaf the fold in choose starts at degree zero and any
update has degree i+1 with i<4−Ks.length. Thus its single returned
degree d is at most the available length. If d=0 the sole list
is empty. Otherwise small d concatenates filtered lists of lengths
1 through d, over weights [1,2,4,8,16,32]. For a strictly increasing
alphabet, cwrAux gives nondecreasing lists of the specified
length with no repeated list, by induction on fuel. The branches
for positive length use respectively at least one initial letter
and no initial letter. Even insufficient fuel merely prunes the
tree. Filtering preserves distinctness. Hence two different
retained lists differ in multiplicities, since sorting reconstructs
a nondecreasing list from its multiplicities. Appending the same
Ks preserves the difference. Neither zero coefficients nor ties
in the degree optimization affect this argument.

For a list of length at most four the key is the sum over j from
0 to 7 of count(2^j) · 5^j, by induction over the additive fold
with arbitrary starting value and log2(2^j)=j. Each count is
below five. Successive remainder and division by five recover
every multiplicity, proving key distinctness in Words.raw.

Apply Loop.sort_perm to retain distinctness after msort. For a
suffix of this permutation the optional key returned by the foldr
in resolve equals none for the empty suffix and some key of its
first element otherwise. This follows immediately by cases since
both branches write the current key. As the next prepended key
differs, the drop branch never executes. By induction the first
component is the whole suffix. The final length equals that of
raw, exactly the Boolean check. This proof needs neither stability
nor a bound on the depth of the sort.

## Selection at exceptional roots

This is the selection part of LowBillCensus §6.2.2.5.4.1.5.7.2
under the separate layout, site and mask hypotheses. Use the
installation of [InteriorRateCertificates](InteriorRateCertificates2752.md).
For j<t≤35 take left = I.cover.getD t 0. The coverage hypothesis
and the theorem above use that same key as Rates.per. There are
ten site values because t+10≤45. The two raw slots and eight
marker maxima are clamped below by 32, so numerator_pos applies.
With the site cap 65536, marker_cap applies too. Transform.matched
supplies TK, PK compatibility, and the local donor comparisons
pass to the flag maximum by monotonicity. These are the tariff
inputs to priced_sel.

* For the first root use donor one and H=H' the full sum of
  undeducted monomials. Every filtered sum is bounded by it by
  nonnegativity, and the product of donors is one even for the
  empty set. Its targets have no deduction. The dummy H is
  excluded from both products in staged, and the actual fee
  comes from the first-payment comparison. A unit charge in per
  does not have to bound this dummy H.
* For t<j the marker family is empty. Apply early_sel with the
  two site entries x,y of per. The live implication follows
  from Positive.live by doubling 2^t. If both entries vanish
  both singleton costs vanish. If x=0<y the vector has weight
  one only on O. If both are positive each gets half, exactly
  representable as RK.alpha is even. The two singleton costs
  are bounded by max(x,y)/65536 each when live. Multiplying
  that bound by the live count and rounding up gives the
  required charge including the empty case.
* For 36≤t<44 use donor one on all sites and late_sel with
  h=44−t and p=max(v.drop 2)/65536 for the per site vector v.
  The vector extends through date 45, so the suffix contains
  at least one live site by Positive.live. The upper cap gives
  p≤1. At h=1 complete rounds p directly. Otherwise substitution of
  p=r/65536 and v=a/b in p²+2pv+v²/p gives the numerator
  and denominator of the complete loop, with b positive by
  induction. The marker comparison and the forest injection per
  term give the fee bound, and the two singleton costs are at
  most the sum of the first two entries divided by 65536.
  Rounding the two parts upward separately gives the per
  charge. No late donor is read by a positive transport edge.
* At an unused root outside the two charged sets, donor one
  and the full sum also suffice, with H' enlarged to H by
  monotonicity under deduction. An empty family contributes
  zero. The layout must still keep terms used for coverage.

The proof of completeness is unconditional. The selection
conclusion uses the named physical inputs including the site
cap for every per call, not just the four arrival rows.
