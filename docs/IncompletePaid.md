# What remains after Assembly

This inventory follows Uniform2754IncompleteAssembly at `89364f12`, the
[physical row definition](../src/Uniform2754IncompleteRowsSound.lean) and
the [ownership map](IncompleteRowsSound.md). The 482 μG line **remains
open**. The current replay also exceeds the time gate before adding these
checks.

## Exact interface

For a chosen `D : GapData`, the sole premise of `Assembly.sound` is
`Assembly.Paid D`. This is a proposition about the actual ticket law.
A file of numerical prices by itself cannot satisfy it. For every served
cell and length L below, put A = D j k i, q = i.val+1 and t = j.val+1.
Only the selected branch needs proof.

| Branch | Required comparison under the uniform bucket × ticket law |
|---|---|
| A.explicitForest L is true | For **each** c = 2…q, probability of bySize j k L c ≤ 2 × (A.primary L c).mass A.moment q c × sum of A.dot q over A.forest L c. |
| A.explicitForest L is false | Probability that some w satisfies runAt j k L w ≤ 2 × premium A.moment q 0 (A.tiltPrice L) × A.area L × A.dot q (A.tilt L). |

`runAt` includes gapAt, a primary split of length L with ≤ q+2 roles,
a matching frame and actual roots. `bySize` additionally demands an
injective physical clipped secondary trail of size c at the selected
height. These are existential events. The same ticket can be in several
events. A bound for one predetermined list does not suffice.

Assembly supplies the cover, size bounds, both sums and unitCap.
The factor two must be justified **inside** each comparison above and
is distributed by Assembly. Do not apply it again. For the final
`Assembly.budget` the additional premise is
`totalCost (incompleteQuote D) ≤ limit`, here limit = 482 in the
ledger's μG units. The limit is separate from IncompleteRowsSound.

## Responsibility for discharging the interface

The next table decomposes those two inequalities into work items. They
are not extra Lean parameters to sound. W3 owns the comparisons, the
physical side supplies the process laws and their identification, and
deferred tables supply kernel-checked numerical witnesses.

| Owner | Deliverable | Status or missing connection |
|---|---|---|
| Physical side | Map actual D1 releases, assignments and same-word ranks to the stopped prefix law at t. Identify actual moments with the quantity bounded by the D1 export. | Occurrence normalization is already in Assembly. The bridge to the exported D1 ceilings is still needed. |
| W3 | Cover the **joint** event by positive stopped assignment terms. Group by last stops, inject into q labels, charge the compulsory exception once, extend moments before substituting ceilings. | gapMoments controls the primary marginal. It cannot be multiplied by an independent secondary or suffix probability. Preserve the live conditional law through both lists. |
| W3 | Sum both primary trails with their endpoint and edge fees, include aliases, and compare each admissible reuse count with the selected scalar or degree bill. | Support, symmetric pruning and local fees are available. The recurrence and the sum against the same history remain. |
| W3 | Explicit branch: group by last occupied generation, prove the height difference for positive marked counts and include every key at c. Area branch: bound the full joint generating sum, the residual correction and coefficient extraction. | shortList and rescale provide actual list geometry. Local reuse and tilt bounds do not yet sum the assignments. |
| Physical side | Identify the target continuation, helper transition law, Uniform12 rank and guard specs and the terminal guard invoice with those used by the physical process. | Supply the path alternative's send and return law including guard candidates. If no path is selected its physical bound is unnecessary. |
| W3 | For the chosen route prove the conditional path or cut bound through the same suffix, including anchors, restoration, returns, extensions, fresh labels and exact multiplicities. Map to the positive wave or terminal fold and prove both chord endpoint sums. | cutBound controls a site at the cut. It still needs continuation with the same future bits. markerChord requires endpoint sums. Local masks and transports do not prove the full assignment-to-fold inequality. |
| Deferred tables | Supply D, selected branches, keys, prices, routes, all upper bounds and arithmetic below. Supply the final totalCost comparison. | A numerical minimum needs one valid attaining choice. The same route must serve every degree in a dot product. |

A concrete Row already requires Windows.checked, Roots.sound for every
positive root degree, positive primary and tilt prices, the short condition
and Term.allowed. IncompleteBooks supplies the window evidence. A finite
root lookup still needs a total sound fallback, for example max(1,x)
off the checked domain. Roots.sound alone gives no monotonicity. Use
the power inequality on the actual radicand or a proven upper bound.
The types impose **no** adequacy condition on moment, rho, area, marks,
primary coefficients or forest key coverage. Those obligations belong
to Paid.

## Counted domain

Run `python3 -B tools/incomplete_paid_counts.py`. It checks every served
gap digit against the generator. Counts use widths 16, 32, 64, loads
4…28 and dates 2…28. They exclude the extra rows of the archived export.
A choice manifest is absent, so full menu sizes and selected obligations
must be distinguished.

| Quantity | Count |
|---|---:|
| Cells, then stopped moment ceilings for degrees 0…q | 2,025 and 34,425 |
| Width-independent (q,t,L) triples, then width-specific branch choices | 11,527 and 34,581 |
| Mandatory area choices, then short choices with either branch | 19,191 and 15,390 |
| Explicit comparisons if every short choice uses the forest | 239,760 |
| All comparisons if every short choice uses the forest, including mandatory area | 258,951 |
| Height key uses across (q,t,L), then distinct keys (L,h,G shifted right by J−h) | 40,360 and 508 |
| Dense forest dots over keys and c = 2…q, then products for one shared route per dot, before omitting zeros | 626,190 and 12,923,500 |
| Path values, then eligible uncapped projections at 28, 32, 36, 40, 44 | 675 and 325 + 425 + 525 + 550 + 675 = 2,500 |
| Cut rate cells including the zero singleton, then nontrivial suffix chord power checks | 42,500 and 30,400 |

The exact number of probability inequalities for a manifest is 34,581
plus the sum of q−2 over selected explicit choices. The dot counts assume
sharing across widths as in the replay. They count a dense menu with
one route per dot, without alternative search. If choices vary with width,
count their distinct versions separately.

## Deferred data checks, current route

These are counts of scalar outputs or comparisons, not counts of Lean
declarations. Each bound requires a checked derivation from its recurrence.
No new large table replay was run. The gate is measured only. The full
proof on the current route comes first.

| Data check | Required values and direction |
|---|---|
| Prefix | Upper-bound every stopped moment through degree q, 34,425 comparisons. When using the archive include its 1.000002 inflation and 2⁻⁵⁵⁰ floor, the initial multiplier and the selected prefix scale. Prove the physical bridge separately. |
| Primary | Minimum generation max(0,11−log₂ u−t). For c, round up to the least offered reuse cap ≥ c. The edge menu has 320 (generation,L,cap) keys × 12 scalar prices = 3,840. The alternative has 128 keys × 29 degree coefficients = 3,712 and 128 × 2 prices × 2 consumed alias components = 512. Bound each coefficient from above, and certify the premium maximum over d = 0…q−c. |
| Explicit markers | 508 served keys × 4 nodes × 29² = 1,708,912 dense numbers. The full historical file has 517 records. Check the marked recurrence, zero and degree support, 44 base powers for j = 0…10 and nodes 4,6,7,8, then upper chords for used degrees. The height difference needs its own proof before rounding. |
| Tilt | 216 (generation,L) keys × 4 prices × 4 evaluations = 3,456. Prices in thousandths are 7,9,5,11. Evaluations (1000x,e) are (0,8),(40,4),(120,6),(200,8). Bound the positive recursion including its exponential factors, divide by x^r on positive nodes, and interpolate on 4,6,8. Check up to 11,527 residual area factors using the actual horizon. |
| Phase and path | Use the 25 checked window books and exact uncapped projection or prove an upper ratio for each of 2,500 cuts. Check up to 675 corrected path prices. A correction external to Row.rate must be absorbed into a proven dominating bill. |
| Early waves | E28 and E32 each have a 30 × 30 lookup domain with denominator 2^120. IncompleteClosed29 already proves both entry inequalities. Keep the seed and capacity links, including the separate virtual diagonal of 30 cells where required. |
| End folds | Cut 36 has 9 offsets × 4 nodes and cut 40 has 6 × 4. Check 60 × 29² = 50,460 dense outputs, including zeros. Check 60 × 11 marked prices by eighth powers before sharing duplicates. The rank input has 315 × 17 entries, the guard bill 29 × 5 from 15 fees, and rho 29 upper bounds. Cut 44 uses the closed form, 7 offsets × 4 nodes × 15 = 420 triangular outputs with h ≤ 4. |
| Final arithmetic | Verify each selected key and its allowed route, upper roots by integer powers, exact rational products and sums or outward bounds, then 2,025 cell prices and one weighted total. No search for a minimum is needed. |

The offered caps and evaluation grids follow the replay generators
`pack_join_incomp_edge.py`, `pack_join_incomp_tilt.py` and
`pack_join_incomp_marks.py`. Missing manifest fields include which short
branch won, which scalar or degree alternative and price won, and the
route for each vector. The archived aggregated CSV cannot certify those
choices. As a cross-check, applying the exported factors to the archived
weighted column with `tools/incomplete_cost/line_total.py` gives
481.765823 μG at 11/8, about 0.234177 μG below the limit. This is a
diagnostic on rounded exports. The [phase audit](IncompleteRisk.md)
records the conditional ceiling. Neither calculation proves the premise.

## Kernel measurements and sizing

[Gate inventory](Uniform2754GateInventory.md) gives 45.63 hours on two
workers, 43.23 Linux-scaled and 36.26 with tables repriced. The measured
portion alone is 70.61 worker-hours against 20 available. The current
aggregate therefore does not fit ten hours. These are historical models,
not a new timed build. [Row inputs](IncompleteRowInputs.md) reports
11 and 16.5 minutes for the two existing wave stages. Its 15–25 hours
for 60 end tables and 1–3 hours for assembly are extrapolations.

The script also counts the following **candidate evaluation domain** of
[EndFold](../src/Uniform2754IncompleteEndFold.lean). Restrict the requested
states to k+h ≤ 28 and r ≤ h, and to k = 0 for the final entry.
The state restrictions and any omitted zero terms require proof.
A whole-vector Reach certificate must also handle states outside this
domain, for example by a proved fallback.

| Required states or loop visits across the 60 tables | Guard word | Paid word at cut 36 |
|---|---:|---:|
| States with marked degree | 269,700 | 15,660 |
| Inner index tuples before the wordKernel condition | 3,494,683,706,880 | 396,896,561,280 |
| Products after degree restrictions, before mask sparsity | 30,672,580,800 | 6,971,982,336 |

For fixed h,n,h₁ write h₂ = h−n−h₁. The last line counts
16(n+k+1)(n+1)(h₁+1)(h₂+1) across admissible splits with h₂ ≤ 4
at the guard. The 24 pay stages add 863,040 degree products.
These counts exclude generation of the factors and are not operation
lower bounds. Re-running the existing standalone KernelBenchPacked with
Lean 4.33.1 and one worker took 8.14 s wall, 6.73 s user, 0.64 s system
and 4,552,425,472 bytes peak RSS for 100,000 synthetic steps. A step
there is a scalar times a packed vector. It is not a three-polynomial
product and cannot price the end recurrence directly.
