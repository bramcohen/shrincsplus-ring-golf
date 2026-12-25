# Map of obligations 11 to 13 onto the ordinary tables page and its scripts

Status, 25 December: a second reader's map of items 11 to 13 of
[CandidateObligations.md](CandidateObligations.md) against
[CandidateOrdinaryTables.md](CandidateOrdinaryTables.md) and the evaluator scripts (Ordinary.py,
Product.py, Product.cpp, ProductRows.cpp), from that reader's own reproduction run and a reading of
the code. No new run and no judgement of the mathematics. Line numbers are in the scripts as read.
Each entry gives the clause, then where it is covered, then what is left.

## General

The page and both scripts are arithmetic. The page says so twice (the checks reproduce the arithmetic and leave the physical comparison open; the Product recurrence has no equivalent definition in the control tree). So for items 11 and 12 the scripts show which rule was priced, never that the rule is a bound.


## Item 11: ordinary one-row law

- **11a** direction counts: Product.py profiles (102-129): 13 columns, three exits each for initial, ordinary and marked owners plus four send counts, from the alphabet bank by signed corner differences (54-99). Computed, pinned by digest ffe0632c. No statement on the page names them direction counts; the page has only the digit sums 8, 9, 12, 12 and the guard 22, total 147.
- **11b** masks: profiles skips any window meeting the mask (112); ProductRows.cpp runs masks 0, 2, .., 14 with sign by parity (107-115), an inclusion and exclusion. The page does not mention masks at all.
- **11c** first entries: Product.cpp step, the case t = 1, l = 0 (402-405) pays (n - w) rate / quiet and w rate x refund[1]; the page has only the words all entry refunds. The obligations page says first-entry accounting was checked on paper and own code by someone else; nothing in these scripts tests it.
- **11d** lane zero: M0 is the field top (160-165, 451); the page says M0 is lane zero. --check-pages compares 1302 lane-zero fields with the control pages, which are private.
- **11e** actual activations under FourStep.portion_full in place of ChainBins.arrivals: NOT COVERED by page or scripts. ChainBins.arrivals is at Uniform2754ChainBins.lean 34 and row at 87; FourStep.portion_full is NOT LOCATED on main (searched src for portion_full and for FourStep; only the obligations page has the name). The scripts use fixed rates per block (Product.py rate, 455-464: u/(u-1), (2u-1)/(2u-2), (32u-31)/(32u-32), then 1), not an activation count.
- **11f** no domination of the old row: consistent with the page (the full-grid control ceiling 26119.892198136 cannot replace individual rows); not tested here.

## Item 12: Product comparison

- **12a** positive-part induction on histories: NOT COVERED. The transfer (step, 340-425) is a forward recurrence on packed lanes with upward rounding; no positive part is taken in the recurrence except the clipped bins of Product.py 77-79 and min(1, v) in quota. The induction is the paper argument.
- **12b** quota and late-pair bound: Product.cpp quota (232-270): four shifts, rho = 1/(16 (u-1) quiet), the third and further marked pairs charged at floor(n/2), applied only at block j = 3 (366-367). The page does not describe the quota. Late pair: NOT LOCATED under that name in page or scripts; the l >= 2 factor 4^l (409-410, 303) may be it; the text does not say.
- **12c** quiet restricted guards: guard (206-230) with denominators 48, 12, 6 times 40 and numerator 2048 x 39; guard_inputs in Product.py (150-260) builds the guard from weights12 by unions of contributions. The page gives 39/40 and the guard digit sum 22 only.
- **12d** branch to scalar on first discard: drop (292-307), the scalar radius paid outside the detailed budget when k + t + l > 8, t + l > 4 or q - n + t > 9, with refund[n] and growth; added before the detailed terms (351-353). MATCHES the page sentence (include the first-discard scalar payment in both; accumulate including the upward first discard).
- **12e** chord and clipping: chord = the interpolation between two older counts (offer, 393-400, only with olderCut = 0 and blocks 3 to 9) and between lanes at the root (weights 15/82 and 67/82 at width 32, 439-453; MATCHES the page). Clipping = bins in Product.py 77-79 and the caps A = 8, S = 9, T = 4 (27). That a chord is an upper bound needs concavity or monotonicity of what is interpolated; not on the page, not tested.
- **12f** all refunds first: refund[i] = (40/39)^i (78-80), applied in drop, in the entry terms and divided out at the root by refund[q - k] (450). The page says use all entry refunds. Order (first) is a proof matter; the code only shows they are all applied.

## Item 13: band and grids

- **13a** the 40 Product bounds including lane zero: computed and reproduced (40 rows, 13743 bytes, digest 48ce97c8; the band is exactly 6-27 at width 16 and 9-26 at width 32).
- **13b** the 44 aligned means, cell by cell: a literal of 44 packs in Ordinary.py (181 on), decoded as on the page (v_k at 160 k bits, D with binomial weights over 2^244). Tied to Mean.aligned, initialInt and subtotal only through --check-pages on private pages (run by the reader: 84, 1302, d5b6d9ca). On main the three Lean names exist (ChainDetailedPages 34, ChainDetailedSum 25) but the page data they would read is not there.
- **13c** both sums on the same M1, columns and ceilings: the join and the two subtotal columns reproduce (9190.958993358 and 27936.335913419, the reader's own sum). M1 = f x 2786.815191 + s x l is stated on the page and computed nowhere; l is open. Ceilings: the scripts round up once at 10^-9 after summation and say no 2^-20 rounding here, so the ledger ceilings of item 15 are not applied in this grid.

## Differing conventions

- **D1** the band. The obligations page calls the 40 cells Band.fields; no such name is on main under src (namespace Band exists in Alias29CoverTrail and Uniform2754IncompleteSides, without the candidate cells). The tables page defines the band by its table only.
- **D2** widths. The page says Product at width 64: none. Product.cpp still has a width 64 branch (lane 17, weight 331/414, thresholds 1, 149/82, 745/207), reached by --all-cells; the 84-row grid does not use it.
- **D3** rounding. Tables page: exact rationals for the sums, upward at 244, 60 and 20 bits inside. The control (Mean pack) is at 160-bit fields over 2^244. The ledger elsewhere uses ticks of 2^-20. Three precisions meet in item 13.
- **D4** K in the weights. W uses s = K/4002 once and the page says T supplies no factor; M1 uses f = K/4379 on the paired bound, which is at 4379. Two normalisations (4002 and 4379) appear in one total, on purpose according to the page; a port has to keep them apart.
- **D5** lane count. Product.py make_input writes 66 lanes (499), Product.cpp has L = 48 positive lanes and the page comment says 48 positive lanes; ProductRows.cpp has lanes = 16 for bins. 66 was not reconciled with 48 plus padding; the digests match, so this is a naming question only.
- **D6** item 11 speaks of a one-row law and of ChainBins; the tables page says the Product recurrence has no definition in the control tree. So item 11 has no Lean object yet on either side.

## Summary

Arithmetic reproduced: 11a, 11b, 11d, 12b (quota), 12c, 12d, 12e, 12f as code; 13a, 13b, 13c fully. Stated on the page: 11d, 12c (constants only), 12d, 12e (root weights), 12f, 13 all. In the code but not on the page: masks, the quota, the caps 8, 9, 4, the block rates, the older-count interpolation. In neither: 11e, 12a, late-pair by name, M1 as a number.

