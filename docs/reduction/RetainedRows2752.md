# H1, H2 and H2m — retained events and cell certificates

Use [heavy_of_retained](../../src/Uniform2752LargeRetained.lean).
The event argument and root elimination are in
[RetainedContact §§1–10](RetainedContact2752.md), including the
compulsory arrival. Here are the connections to the row tests,
a certificate design for the signed sums and directed comparisons,
and all the integer targets. The eight-endpoint sweep route here
avoids any dependency on ninePrice or nine_room from a donor branch.

## 1. Event transport

At q=i+1, u=16·2^k, identify a helper with its index, including
duplicates of the same ticket. For fixed target r take the center
set at t to be the helper indices visiting the target site at t.
Expanding [physical](../../src/Uniform2752MarkedPhysical.lean), the
first two hits are exactly these sets at 0,4, and boundary b uses
8+4b. The fourth hit set for block b is the union over i=0…3 of
indices outside the center at 4b+i and inside at 4b+i+1. Indeed
membership in [block_arrivals](../../src/Uniform2752MarkedBlock.lean)
is this existential. Count each such index once. On the physical
four-turn window the run property used by RetainedContact prevents
two entrances of one label. Thus the record count m agrees with the
union cardinality, including a fourth-turn arrival. A compulsory
arrival already occupies one of these m positions. Neither predicate
tests resolve.

Negating the four threshold disjuncts yields precisely the retained
filter with bounds (29,15,12,14) for sweepAllowed and (33,18,12,14)
for allowed. Use this substitution under the finite sum at each
target and assignment, preserving the intersection with regular
or deepAt j. The multiplication by W is outside this sum. Apply
RetainedContact §10 before its omission charge to the former and
§9 before spill to the latter. Put S(30,16) inside the sweep price,
S(34,19) inside the early price only. Middle has no spill in its
hypothesis. One cannot obtain these comparisons by subtracting a
spill bound from an unrestricted upper bound.

## 2. H1 integer witness

Use [the sweep replay](scripts/Uniform2754WorkerThreeRetainedH12752.py)
at OLD, bits=112, grid=176. Let n be the book's target count,
D=16n, c₀ the entering cap, a=14 for nonempty arrival support
and zero otherwise. For each subset S of the four turns count
configurations missing every member of S. For each common target
profile obtain old and supported-arrival pairs (x,y),(v,w) from
the intersection counts, summing the supported arrival pairs
before taking powers. For c entering, m arriving and h surviving,
the contribution including multiplicity b is

    b ∑_{i+j=h} choose(c,i) x^(c−i) y^i choose(m,j) v^(m−j) w^j.

Sum over profiles to get I(S). Use this coefficient formula directly
in naturals, avoiding packed integers. A mask R contributes to I(S)
exactly when S⊆R. Process masks in decreasing numerical order and
verify the natural equality

    I(S) = E(S) + ∑_{R strictly containing S} E(R).

The unique E(S) is the exact-mask count by descending induction.
This verifies signed inversion with no truncated subtraction.
In particular ∑ E=I(∅). A check only of that total would be too weak.

For endpoint e use its own price P for arrivals, the maximum
in this block. Multiply each E by

    D^(c₀−c) (2·2048·D)^(a−m) (a!/m!) P^m

over denominator n D^c₀ (2·2048·D)^a a!. Apply the four mask
factors, numerator ρᵢ on a missing turn and 2^112 otherwise,
denominator 2^448. Sum over m and masks admitting c+m−h exits.
In blocks 0…8 the limit is the tested endpoint plus two in
block zero at width 16 only. The last two blocks have the permanent
caps. Use the same prices for both limits of one bracket.

For each backward cell with nonnegative numerator matrix B and
denominator d let z=∑ B(c,h) v(h), where v is the next integer
vector in units of 2^−176. Verify dL≤z<d(L+1) for the lower
pass and z≤dU<z+d for the upper. At the terminal use the same
checks with z equal to the rational numerator times 2^176.
Induct backwards by positivity. Multiply the resulting initial
vectors by choose(q,c)(u−1)^(q−c) and divide by 2^176 u^q.
Use endpoints 1,2,3,5,8,13,20,29, omitting the lower pass at 1.
Each bracket uses upper at e minus lower at its predecessor with
tariff e. The masks are exact before any price substitution, and
the paths surviving this subtraction are the disjoint exit classes.
This proves the sweep comparison using the directed ceiling of
[RetainedH1 §2](RetainedH12752.md). Cross-multiply the final row
including sweepCharge against the integer below.

## 3. H2 and H2m

In §9 of RetainedContact use both flag branches and the same
exact-mask test with the flag and front indices retained. For a
single changed block use the augmented row-vector transition
(V,Z) ↦ (VX, ZX+VY). Distributivity gives one term for each
possible location of the change and the ordinary front term.
Apply the preceding two directed checks at 200 bits to the
backward action. Keep the old endpoint tariff on both copies of
each unchanged bracket. At distance 44−j of 9,10,11–12,13–16,17–18
the middle increments to the triple and other guard numerators
are respectively (15,27),(3,63),(3,3),(0,3),(0,0). Apply these
at each original flag before the contraction.

For q=29 at u=32 only replace (3,5] by (3,4] and (4,5]. In
millionths of one tick, the old lower less the two new uppers is

    early   4852425043877 − 2676529055882 − 657643661256 = 1518252326739
    middle   106434115835 −   62654442015 −  14320388608 =   29459285212.

These are differences of computed quotes. Since the unchanged
part is identical, subtract the whole-tick floors from the old
ceilings 48351916 and 1397158. This gives 46833664 and 1367699.
All other cells use the original ceiling individually. The totals
are 388974387 and 9256927, with the separate middle spill 21242
giving 9278169. No extra µG is needed.

## 4. Targets

Columns are widths. Through 45 entries are early / retained middle.
From 46 onward each entry is sweep including spill. A dash is
outside the live range. The sweep column sums are 1199707, 4037459
and 47150. The entries come from [LargePortTotals](../../src/Uniform2752LargePortTotals.lean)
and [LargeOriginalCaps](../../src/Uniform2752LargeOriginalCaps.lean)
with the two revisions above. These are finite certificate targets.
The arithmetic replays and paper proofs do not constitute a Lean
check of the physical kernels.

| q | 16 | 32 | 64 |
|---:|---:|---:|---:|
| 29 | 71332751 / 2380069 | 46833664 / 1367699 | 460930 / 12063 |
| 30 | 46070240 / 1385769 | 34802453 / 902078 | 331583 / 7810 |
| 31 | 34115674 / 852558 | 25667309 / 589486 | 246627 / 5151 |
| 32 | 21874593 / 464526 | 19023690 / 363553 | 178091 / 3129 |
| 33 | 12704454 / 230906 | 12331154 / 199275 | 116115 / 1727 |
| 34 | 8170520 / 118692 | 8825387 / 113308 | 83433 / 986 |
| 35 | 5349958 / 61549 | 6439088 / 64827 | 61575 / 569 |
| 36 | 3463406 / 30405 | 4638071 / 35278 | 44592 / 312 |
| 37 | 2281939 / 14242 | 3410501 / 18194 | 33284 / 163 |
| 38 | 1557300 / 6610 | 2590070 / 9307 | 25299 / 84 |
| 39 | 1173936 / 3167 | 2171587 / 4924 | 21469 / 45 |
| 40 | 940076 / 1496 | 1927260 / 2569 | 18950 / 24 |
| 41 | 826999 / 740 | 1899545 / 1400 | 18776 / 13 |
| 42 | 890656 / 373 | 2320605 / 772 | 23013 / 8 |
| 43 | 517565 / 172 | 1433958 / 391 | 13596 / 4 |
| 44 | 262264 / 93 | 805113 / 233 | 7821 / 3 |
| 45 | 143241 / 46 | 489313 / 127 | 4893 / 2 |
| 46 | 663483 | 2203894 | 25944 |
| 47 | 296685 | 960682 | 11113 |
| 48 | 128678 | 446355 | 5152 |
| 49 | 58216 | 208922 | 2397 |
| 50 | 27965 | 102982 | 1191 |
| 51 | 12753 | 51268 | 591 |
| 52 | 6016 | 26993 | 322 |
| 53 | 2849 | 13593 | 161 |
| 54 | 1357 | 7205 | 80 |
| 55 | 671 | 4298 | 48 |
| 56 | 344 | 2492 | 29 |
| 57 | 202 | 1607 | 18 |
| 58 | 125 | 1237 | 13 |
| 59 | 85 | 977 | 11 |
| 60 | 71 | 880 | 10 |
| 61 | 67 | 869 | 11 |
| 62 | 45 | 667 | 8 |
| 63 | 30 | 544 | 8 |
| 64 | 21 | 412 | 6 |
| 65 | 16 | 362 | 6 |
| 66 | 14 | 360 | 6 |
| 67 | 9 | 340 | 7 |
| 68 | 5 | 261 | 7 |
| 69 | – | 153 | 5 |
| 70 | – | 69 | 3 |
| 71 | – | 28 | 1 |
| 72 | – | 9 | 1 |
| 73 | – | – | 1 |
