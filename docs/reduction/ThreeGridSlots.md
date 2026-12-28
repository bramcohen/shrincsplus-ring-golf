# Which charges dominate with slot-dependent return rates?

Run `python3 -I -B docs/reduction/scripts/three_grid_slots.py --pilot` with the [Pairs](ThreeGridPairs.md) toolchain. Including the grade-zero 1/512 correction, the [old pool](ThreeGridOld.md) B and C bounds and the proposed single-site pricing below gives **16001334355 ticks** (3.725601 μG). This exceeds the 9245999665 tick booking by **6755334690 ticks** (1.572849 μG). No claim of an unavoidable deficit follows from an upper calculation.

Use the [reserved pilot](ThreeGridReserved.md) at row 10, j=27, width 16, with the scale 1/2 policy. Instead of reserving a future word at release, use the two waiting cohorts of [Return](ThreeGridReturn.md) and the following slot factors over the different-owner base. An alignment at word entry can have its alias one site before the word.

| Cohort at d | d−1 | d | d+1 | d+2 | d+3 |
|---|---:|---:|---:|---:|---:|
| X, released d−11…d−8 | 2 | 2 | 2 | 2 | 1 |
| Y, released d−7…d−4 | 0 | 0 | 0 | 2 | 2 |

**Conditional calculation.** These vectors are inputs. In particular a double-unit release followed by a gap-nine alias can need four pointwise. The calculation assumes the return comparison has already paid for that exception, including on selected witness terms. It does not prove that step. No change to the signature scheme or security theorem follows from this sensitivity test.

Run `python3 -I -B docs/reduction/scripts/three_grid_slots.py` with the [Pairs](ThreeGridPairs.md) toolchain. Append `--direct` to retain only direct service. Keep the selected witness charges of Reserved in the ordinary run. Before the single-site change the total with slot factors is **26980553846 ticks** (6.281900 μG), versus 32109303472 ticks with uniform factor two. Omitting all terms that use three or more young arrivals in any word leaves 26979145380 ticks. The difference is about 0.000328 μG. Both runs use upward rounding, so this difference includes rounding effects.

## One change at a time

The amounts are μG, rounded for display. The last column is the decrease from the slot calculation. Rows overlap and cannot be added. Omissions include genuine service or valid options. They identify where a stronger physical argument could matter. They are not upper certificates for the original account.

| Omitted contribution or alternative | Remaining | Decrease |
|---|---:|---:|
| Named C assignments | 0.797495 | 5.484404 |
| All old active options | 1.610454 | 4.671445 |
| Old C | 3.419948 | 2.861952 |
| Old B | 4.284636 | 1.997263 |
| Sample names at 12 | 4.598557 | 1.683343 |
| Old A | 4.834248 | 1.447652 |
| Both X and Y | 4.927972 | 1.353927 |
| Two-child service | 4.967553 | 1.314347 |
| Active exits at 21…23 | 5.118251 | 1.163649 |
| Active exits at 24…28 | 5.159877 | 1.122023 |
| Sample names at 16 | 5.261871 | 1.020029 |
| X | 5.292208 | 0.989692 |
| Active exits at 17…20 | 5.534903 | 0.746997 |
| Y | 5.853435 | 0.428465 |
| Named B assignments | 6.166369 | 0.115531 |

Old means unused or last released through 16. Earlier sampling takes three names from all inactive cohorts at the indicated boundary, applies the base marker cap and forbids their subsequent service. Ordinary sampling is at 20 and allows a final release during 17…20 with the corresponding marker factor. Named C already contributes to the directed family. Removing it from the upper alone would not justify a lower price.

## Calculation

For each mask atom form four linear polynomials, for continuing labels, free arrivals, X arrivals and Y arrivals. The last two reweight each arrival by its alias slot before summing paths. For b and c arrivals drawn from X and Y, use the product of their two forms to powers b and c. Choose the labels by the ordinary binomial counts just once. All other factors, including pending-mask signs, are unchanged.

Compute these products separately for 1≤b+c≤2. When b+c=0 reuse the ordinary matrix. Above two use the ordinary matrix multiplied by 2^(b+c), or drop the term in the second run. This comparison is on positive path sums after mask inversion. All signed transforms use integers and are checked for nonnegativity before rounding. The scalar test routes every nonzero b+c through the ordinary matrix with the factor two per arrival and recovers the uniform calculation.

## A proposed single-site price

At this pilot only, leave the near image and grade-zero far unchanged. Give the generation-one far and middle roles active coefficients 4/1024 and 2/1024 relative to their respective marker masses. The calculation with these coefficients gives **16001334355 ticks** (3.725601 μG). This is a proposed change to [marked resize](ThreeGridChanges.md), separate from the seven-change comparisons. The proof below is on paper.

For each trimmed support write M=massAt 29. The guide fixes a single site there, with [marker offset](../../src/Uniform2754ChainThreeMarked.lean) x=0 for far and x=1 for middle. Keep the original Visit at date 27 and grade one. Change the account parameter to 2M/3 or M/3 respectively. Its inactive tariff is then 2M or M, covering cardinality by sparsity at 29. Its active tariff is M/256 or M/512. The opening idle debit still uses actual cardinality.

Construct [Stored](../../src/Uniform2754ChainRepairPhysicalStored.lean) on every subset directly, keeping the original sparsity bound M at 29. Do not assert sparsity with the reduced parameter at the marker site.

* For the ordinary later-site obligation, [delay](../../src/Alias29PinFlexFresh.lean) gives t≥37, with equality requiring x=0. Hence there are at least eight or nine free steps after 29 respectively. For a prescribed destination, each fixed suffix at t has at most ceil(2^(t−29)/2049) intermediate strings from the common site. Applying the original sparse bound to each string gives the required active rate. The terminal exception t=44 satisfies both gaps.
* For the discounted obligation t≥40, at least eleven free steps give rate at most 1/2048, sufficient even for the smaller active tariff divided by three.
* For [Merged.next](../../src/Uniform2754ChainRepairPhysicalMerged.lean) construct the next Club as in Stored.follow. On every subset with the same next marker site use the ordinary later-site bound, since the new group has a strictly later date and proper offset. This also proves Window.carry. Window.sleep has false antecedent at 27.
* For Window.idle use [Club.entry](../../src/Alias29PinFlexEntry.lean) for far with the original M and inactive budget 2M. For middle use [Positive.InteriorClub.entry](../../src/Uniform2754OrdinaryDelay.lean) with M and inactive budget M. Its positive-offset premise is 0<1<2. The two entry lemmas give the required active rates exactly. Both use the same fixed site and original bound on every subset.

The multiplier is fixed by the role, so support restriction, dependence on the target head and invariance under end swaps are unchanged. Use the new parameter consistently in the account and its grid fee.
