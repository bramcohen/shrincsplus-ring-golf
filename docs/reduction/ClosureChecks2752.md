# Proof interfaces and the final acceptance check

This separates the mathematical implications in 0, 1.6.5 and
1.7.1 from running the integrated verification in 10.4, 11.2,
11.4 and 12. The Product candidate is 1430b5574 on
bramcohen/astra-w23-product, based on 9b5586cc3. All claims
about the candidate here concern its statements and paper proof.
The integrated validation is pending.

## Scalar consumers

Keep a fixed cell of width u, load q, block b < 11 and row k ≤ q.
Write N = q − k, p = num u b, d = den u b and
Y = yCommonDen u b q k. For 0 ≤ m ≤ N set

    F(m) = ∑ z = 0..q, yInt fullLow u b q k m z · valT (b+1) z.

The list survivorTotals has length N+1. For each w ≤ N and
each i ≤ w, j ≤ N−w, the index i+j ≤ N is in bounds, so
selectorBill uses exactly F(i+j). Let W(m,w) be the sum of
selPairInt p d N w i j over these pairs with i+j=m.
Let A(z,w) be the sum over m from 0 through N of W(m,w) times
yInt fullLow u b q k m z. Distributing the finite sums gives

    selectorBill(w) = ∑ m = 0..N, W(m,w) · F(m)
                    = ∑ z = 0..q, A(z,w) · valT (b+1) z
                    ≤ ∑ z = 0..q, max_{r ≤ N} A(z,r) · valT (b+1) z.

The maximum here is pMax z at 9b5586cc3. It is taken after
summing over m. Nonnegativity of valT gives the inequality.
Hence the former row test implies the new
one with the same right side. The empty-survivor case N=0 has
the one pair (0,0) at w=0. No maximum over an empty set occurs.

For the converse needed by the consumer, assume just the new
test. Fix the w used by selected. Substitute yInt_div_eq into
the exactRad sum and selPairInt_eq into the two selector sums
as in ProductCuts2752 §Contract. Their positive common multiplier
is d^N · 100^w · 111^(N−w) · Y · 2^244. Dividing the tested
bound valT b k · d^N · 111^N · Y by this multiplier yields
exactly valT b k / 2^244 times (111/100)^w. This establishes
selected_exactRad_le at each admissible w. There is no need to
recover the stronger former test from the new test.

For each cut [a,c) the local offsets enumerate a through c−1.
Joining consecutive ranges by checkRange_join and applying
checkRange_zero at each index proves the full block test.
The old and new checks therefore have the same required
downstream consequences for these tables. Assemble the eleven
blocks with the unchanged seed, root and radius comparisons
via cellScalar_of_parts. Specialize fullRadius_of_cellScalar
and, where exported, scalarRootBound_of_cellScalar on that
same cell. This is pointwise in the continuation table. Changing
the check does not change valT.

A source comparison took the five ScalarCellsA through E files
before the split and the 40 distinct modules named in those
dispatchers afterwards. For each side collect theorem headers
up to the proof assignment, normalizing whitespace. The named
families blk_all_ok, root_ok, rad_ok, cellScalar_ok and fullRadius
have 40 identical headers each. scalarRootBound has 37 on both
sides, with no such export for loads 6, 7 and 8 at width 16.
Adding selected_exactRad_le from ScalarV2 gives 238 matches
with no differing names. The header comparison alone cannot
establish equality of the unfolded checkRowStep definitions.

## Store and rank

For D over the complement of the empty aligned set, introduce
k and i. The canonical proof h of nonmembership eliminates
the positive branch of each dependent conditional. Thus the
three quotes reduce respectively to

    repairRate k i + Load.unitCap k * (D k i h).meanRoot
    repairRate k i + Load.unitCap k * (D k i h).feeRoot
    Load.unitCap k * (D k i h).diagRoot.

This is quotes_empty in AssemblyV. The same reduction applies
to the former definitions because only positive branches changed.
Proof irrelevance identifies the two proofs of nonmembership.
Function extensionality twice and congruence of the weighted sums
give equality of the rates and bills. The additional charge is
zero. For general aligned sets the positive obligations instead
use the three projections of scalarCell.bounds. Equality with
the former positive rates is unnecessary.

RankSlicesAll supplies RankCert.fullSlicesHold for the same
sharedEBank. Applying rankStepHoldsNarrow_of_slices and wrapping
in Fact gives rankStepHoldsNarrow_fact. Use this instance for
Narrow.security_images2752_rankStep at both consumers with
identical R, low and high. SecurityClose2752 has a further
argument hkg. Specialize it to KeygenFloor.hkg. Then the two
applications have the same conclusion images2752.Security and
the same four inputs as SecurityBands2752.images2752_security_of_bills.
No additional rank hypothesis escapes either application.

## Exact target and acceptance

Use [RootWitness](RootWitness2752.md) with the three closed
suppliers and the name collision removed. The resulting proof
term is the application of images2752_security_of_bills to the
reader function chosen there and the low and high inequalities.
All binders over adversaries and budgets are internal to the
reader argument. The result type is the closed proposition
Alias29.U2752.images2752.Security. Its image argument is fixed
by the declaration. The transitive axiom set of the new
application is contained in the union for its constituents,
including the type, definitions and classical choice. Indeed,
follow any path in its declaration dependency graph past the
new root. The first referenced constant lies in the type or in
one of those terms. The rest of the path belongs to that
constant's dependencies. Consequently checking all constituents
against the allowed set suffices. This argument does not give
an axiom report for any as-yet unwritten supplier.

At the same deployed revision require the admitted fixed image,
the closed theorem with that exact type and allowed axioms,
the source and entry comparisons in 10, successful build,
export and replay within 11, and the group and individual
memory checks in 12. The acceptance predicate in row 0 is the
conjunction of these facts. Introduce the conjuncts using the
same manifest and run identifier throughout. A source result
for one revision and a timing result for a different revision
cannot instantiate this implication.

The [protocol](MeasurementProtocol2752.md) requires the
actual header and indexed checks under 10.4, folded selector
under 11.2.1.2, and both consumers, closed target, axiom
report and replay under 11.4.4.2–3. Those measurements remain
pending. No resource conclusion follows from this paper proof.
