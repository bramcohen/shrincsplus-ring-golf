# What remains after the priced cuts?

**58155384 B projected, 24600952 B above the gate.** The submission
does not yet exist. These are integer allocations of a conditional
forecast, not measured sizes of a linked, minified package. The
remaining proofs alone exceed the gate in this allocation. Even
free replacement of every data family leaves 6158611 B to remove.

## Reconciliation

Starting from [FullScope](FullScope2752.md) at 74664543 B,
[SizeRoutes](SizeRoutes2752.md) removes 13554137 B, leaving
61110406 B. The [three replay cuts](ReplayRoutes2752.md)
are hypothetical, with no proof costs added. The earlier eight
reserves give 58004029 B. One more overlap matters. The Fusion
cut also removes ReducedRank0–3, ReducedBank4–7, ReducedBook,
ReducedPacked0–5 and ReducedStripeBook, the scope of 10.8.46
at 77cf0efc4. Restore 219452 raw B. With all nine reserves,
the replay saving is round((7768696−3484168) · (341/467) ·
(4411/4670)) = 2955022 B. Fusion alone is 1687451 B.
This supersedes the eight-row estimate. No extra grid credit.
The syntax rewrites are still a separate sensitivity of +325163
raw B before the private Chain changes. No final pruning pass
has measured their effect.

| Source component | Projected B |
|---|---:|
| Existing S and signer after structural cuts, minifier and replay cuts, including allowance | 29403266 |
| Written direct | 2446856 |
| Additional support after ranked cuts | 23502975 |
| Paper proofs to write | 2762287 |
| KTC | 40000 |
| Total | 58155384 |

| Predominant kind | Projected B |
|---|---:|
| Hand proof or unclassified theorem module, including unwritten | 34217416 |
| Data table | 18442341 |
| Generated proof | 4955511 |
| Support library and allowances | 540116 |

Support in the first table means additional imports, including
large tables and proofs. The second counts only modules classified
as support by their contents. The distinction matters. The split
between hand and generated proofs is less reliable than their sum.
The 24600952 B is an excess over one common cap. It cannot be
uniquely attributed to a kind.

## Thirty largest family and kind pairs

These sum to 37369906 B, leaving 20785478 B in smaller pairs.
Names indicate a representative theorem or check in the family
or an identified consumer, not a proof that every byte is necessary
for that declaration. H means hand or unclassified, D data,
G generated. Existing cuts are already deducted.

| Family | Kind | B | Representative obligation | Smaller statement or implementation |
|---|---|---:|---|---|
| SignLog | H | 5285625 | capReached_of_rootModel | Check shared log induction across layers, preserve first returns |
| Front sieve | D | 5010136 | rowB_eq, ok0c12 | Regenerate short and interleaved streams below |
| RetainedArithmetic | D | 2767777 | lower33_35_1 | Box sharing already charged, no smaller bound found |
| Unwritten | H | 2762287 | images2752_security_of_bands assembly | Multiple outstanding premises, no single deletion |
| FinalP | G | 2030032 | scalarLane_of_bound, receipt6_16 | Existing step batching charged, try a common receipt verifier |
| LowTables | D | 1968165 | Low2752T2.childR | Delta decoder below |
| FinalP | H | 1600167 | witness_guard_le_cstPhysV2 | Preserve witness guard, share proof over pairs |
| RetainedSelection | D | 1546839 | table224 | Regenerate from the polynomial below |
| FinalP | D | 1364065 | eSub_eq_7 in Cell6_16 | Existing EBank rebuild charged, no scalar substitute |
| OrdinaryHistory | H | 1038201 | rootClaim in ProbePickBandsCohorts | Try common cohort lemma |
| LargeFirst | H | 908358 | LargeFirstProduct raw_eq | No reduction of the product identity found |
| ChainRepair | H | 896124 | rates40 | Generalize rate transport over a bounded index |
| ChainWarm | G | 887702 | front14 | Test a single checked family of even indices |
| ChainRadius | H | 801584 | numericUpper | Keep the ceiling, factor the sparse case split |
| InteriorBand | D | 788193 | valG1 | Try shared transport row generation |
| Top2752 | H | 782058 | bDedup_prefix_indep | No weaker prefix property established |
| HighSource | H | 700340 | OrbitFirstScreen witnessed | Retain the witness, no charge-only replacement |
| TransportBottom | H | 615854 | reassemble | Factor address rewriting |
| RetainedDonor | D | 594962 | wire_value | Donor deltas already charged |
| InteriorBand | H | 571148 | transport_le_fast | No narrower bound established |
| HT | H | 552981 | Loaded.first_insert_frame | Test one frame proof parameterized by level |
| OutsideTriple | H | 521349 | total_bound | Keep return cover, share aggregation |
| Cached execution | D | 513729 | readRows | Shared constants already charged |
| ProductScalar | D | 477803 | scalarRootBound_21_16 | Existing suffix packing charged |
| ChainOrdered | H | 440069 | directEarly | No weaker early case established |
| IncompleteD | D | 427155 | amountValueEq2 | Test regeneration of price digits |
| SignOwner | H | 410391 | from_child | Share induction with explicit ownership premise |
| ChainWarm | D | 377099 | seedCheck on Light digits | Test a shorter seed description |
| ChainWarm | H | 372599 | TracePackedStep combine | Share adjacent steps |
| ChainRadius | G | 357114 | Roll22 workEq22 | Test checked ranges instead of individual ranks |

## Three independent structural options

These are the largest new options for which I have concrete
payloads or source producers in this review. CPU figures are
incremental trial budgets, not measurements. Keep every kernel
check and axiom report. Stop crediting an option if its replacement
exceeds the byte budget, or if the queue cannot validate its users.

| Edit | Current B | Replacement budget B | Saving B | Extra CPU s | Δ μG |
|---|---:|---:|---:|---:|---:|
| Selection tables | 1546839 | 74000 | 1472839 | 110 | 0 |
| Low child certificates | 1968165 | 783879 | 1184286 | 230 | 0 |
| Short sets and interleavings | 648781 | 75000 | 573781 | 340 | 0 |

Together these would remove 3230906 B, leaving 21370046 B of
excess. No option is a proved improvement in time.

### Selection

For each of 206,207,208,209,211,214,217,220,224,225,227
propose the existing tab value with eval% of table applied to
Uniform2752InteriorBandTariff.polynomial TK 29 at that index.
Keep small and the full table equality by decide +kernel.
For example the required equation is

~~~lean
theorem table224 :
    table (Uniform2752InteriorBandTariff.polynomial TK 29 224) = tab224
~~~

This is definitionally the same specification as the current
one. Any wrong proposal must still prove equality of the lists
including order and multiplicity. Keep all clients using tab224.
Verify executability and ToExpr support before scaling up.
Budget 4000 B and 10 s per module plus 30000 B shared setup.
Pilot 224 first. Do not also credit any older table encoding.

### Low child certificates

In the twelve LowTables part files replace just 46 list bodies
of ls and rows by decoded triples. For each list start three
previous fields at zero. Store each signed difference d as
2d for d≥0 and −2d−1 otherwise. Use unsigned base-128 digits,
least significant first, high bit marking continuation. Pad
each list to a multiple of four bytes with zero, encode in
the Python base85 alphabet and keep its triple count.

After k triples the three accumulators equal the previous
triple and the cursor is at the next first digit. The invariant
starts at zero. Summing the seven-bit values times successive
powers of 128 inverts the divisions with remainder. Even codes
decode to half, odd codes to minus half of the successor. Adding
to the previous fields therefore recovers all three naturals
and advances exactly to the next boundary. Stop at the count
before padding. Use eval% only to propose the lists. Retain
c8.check, checkLines, checkRows and the recursive OK certificates
and their equivalents in every part. No fee change follows
from changing the representation of the same lists.

The round trip recovers 58937 triples. The input expressions
take 2226492 B, the payloads 670580 B. Leave the other 33299 B
at full layout cost and reserve 80000 B for decoder, reports
and wiring. Charge 5 s per list. The net calculation uses the
already discounted 1968165 B, avoiding duplicate minifier credit.
First test LowTables2P3 with its dependent root.

### Short sets

Start from 3693737 B after guarded pruning and subtract the
existing 3044956 B SSC saving. Replace sl0 through sl23 by
proposals from chunkA arcsL at each index. Retain each c proof
and shortSets_lit. For each of the 44 blocks pc, propose 21
lists in index order. For column j filter pc stably by
colOfA arcsL p = j and pair each retained p with profileA arcsL p.
Use the same drop and take endpoints as the original blocks.
If the pc definitions lack executable code, compute the producer
from the corresponding chunkA slice, keeping the pc expression
in the proposition.

For every prefix consumed by interleave, each remaining queue
is exactly this stable filter on the unconsumed suffix. The first
element appears at the head of its column because filtering is
stable. Removing that head changes no other queue. At the end all
queues are empty. An index outside 0 through 20 fails the head
test. Keep the original closed checks, including

~~~lean
theorem il0 :
    interleave (colOfA arcsL) (profileA arcsL) pc0 L0 = true
~~~

Retain downstream key and weight checks. This substitution does
not change the ColData or BinsData prices. Budget 1000 B and
5 s for each of 68 proposals plus 7000 B shared. Pilot sl0
and L0. A producer with poor evaluation time can invalidate
this option even when the kernel checks are unchanged.

## Allocation method

Run [ResidualMix2752.py](scripts/ResidualMix2752.py) under python3
-I -B on the frozen FullScope directory. The new inputs stage5
and parts2 are LF extracts. The former lists stage 5 keys.
The latter has one tab-separated line per selected source in
module order. It records module, numeric and long-string bytes,
theorem count, generation indicators, generated-header flag,
last theorem and last declaration. Missing names use a dash.
See the script for exact extraction and hashes.

The script removes the three replay edges from both security
roots and retains the incremental signer inventory. Charge local
10.8 cuts to their named families, then spread shared discounts
and the transfer to the remaining core by remaining byte weight.
The signer shares the final discount. This is an allocation
assumption. None of the individual files has an observed final
size. For front support use the guarded ledger, subtract the
named BP2, SSC, column and mask credits from their families
and spread the remaining front edits over the other files.
Keep the three transport replacements at their specific sizes.
Use full layout for direct sources and the guarded exceptions,
and 341/467 for other additional dependencies. Assign the
103823 B reconciliation balance to support, including missing
imports, extrapolations and rounding. No source is counted twice.

Classify modules with at least a quarter numeric or long string
bytes as data. Next use generator annotations, common generated
name patterns and repeated kernel checks as evidence of generation.
Call other theorem-bearing files hand proofs and the remainder
support. Assign outstanding proof estimates to hand proofs.
Group by the first two name fragments after common prefixes,
except for explicitly named suppliers. These are lexical estimates
of predominant use. The ranking does not assert exact provenance.
